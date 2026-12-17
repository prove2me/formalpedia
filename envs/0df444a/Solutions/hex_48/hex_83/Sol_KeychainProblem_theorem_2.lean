-- Prove2me | solution 1 for KeychainProblem.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:41:50.383974+00:00
-- url     : https://prove2.me/submissions/4868dda9-1d1a-4fb4-bafe-3922d8e39a3a

import Theorems.hex_9a.hex_c9.Thm_KeychainProblem_protocol2_optimal
import Theorems.hex_e5.hex_0a.Thm_KeychainProblem_scenario_reward_gap
import Theorems.hex_36.hex_fb.Thm_KeychainProblem_policy_threshold_polytime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Theorems.hex_80.hex_c3.Thm_CookPvsNP_polyTimeComputable_tagged_pair
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime

open KeychainProblem SetCoverThreshold.SetCover.SCT CookPvsNP

private def emit : Option (Bool ⊕ Bool) → List Bool
  | none => [false,false]
  | some (.inl b) => [true,b]
  | some (.inr b) => [b]

private theorem stateless {A B : Type} (f : A → List B) (l : List A) :
    mealy (fun (_ : Unit) x => ((),f x)) () l = l.flatMap f := by
  induction l <;> simp [mealy, *]

private theorem pair_time (f : List Bool → List Bool) (hf : PolyTime f) :
    PolyTime (fun x => pairEnc x (f x)) := by
  have hid : PolyTime (id : List Bool → List Bool) := by
    have e := mealy_polyTime (fun (_ : Unit) (x : Bool) => ((),[x])) ()
    have he : mealy (fun (_ : Unit) (x : Bool) => ((),[x])) () = id := by
      funext l; simp [stateless]
    rwa [he] at e
  have h := polyTimeComputable_comp _ _ (polyTimeComputable_tagged_pair id f hid hf)
    (mealy_polyTime (fun (_ : Unit) x => ((),emit x)) ())
  unfold PolyTime
  convert h using 1
  funext l
  simp [Function.comp_def,stateless,pairEnc,selfDelim,List.flatMap_map,emit,List.append_assoc]

namespace KCGap
open KeychainProblem
variable {n : ℕ}
theorem protocol_props (σ : List (Finset (Fin n)) → Option (Fin n)) :
    (protocol2 σ).Valid ∧ (protocol2 σ).Deterministic ∧ (protocol2 σ).Exploitative := by
  classical
  have hp (h : Hist n) (C : Finset (Fin n)) :
      ∃ a, protocol2 σ h C = PMF.pure a ∧ (∀ k, a = some k → k ∈ C) ∧
        ((identified h ∩ C).Nonempty → ∃ k ∈ identified h ∩ C, a = some k) := by
    unfold protocol2
    split
    · split
      · rename_i e
        exact ⟨_,rfl,fun _ h => Option.some.inj h ▸ (Finset.mem_inter.mp (Finset.min'_mem _ e)).2,
          fun _ => ⟨_,Finset.min'_mem _ e,rfl⟩⟩
      · exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
    · rename_i e
      have hn : ¬ (identified h ∩ C).Nonempty := fun t => e (t.mono Finset.inter_subset_left)
      cases hs : σ (h.map (fun e => e.1) ++ [C]) with
      | none => exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
      | some k =>
        simp only at *
        by_cases hk : k ∈ C
        · simp only [hk,if_true]
          exact ⟨_,rfl,fun _ h => Option.some.inj h ▸ hk,by intro ht; contradiction⟩
        · simp only [hk,if_false]
          exact ⟨_,rfl,by simp,by intro ht; contradiction⟩
  refine ⟨?_,fun h C => ⟨_,(hp h C).choose_spec.1⟩,?_⟩
  · intro h C k hk
    obtain ⟨a,e,hl,_⟩ := hp h C
    rw [e] at hk
    exact hl k (by simpa [PMF.pure_apply,eq_comm] using hk)
  · intro h C hi b hb
    obtain ⟨a,e,_,hl⟩ := hp h C
    rw [e] at hb
    obtain ⟨k,hk,ha⟩ := hl hi
    exact ⟨k,hk,(show b = a by simpa [PMF.pure_apply] using hb).trans ha⟩


end KCGap

private theorem table_le (I : ScenInst) (hv : I.Valid) (L : List (List (Finset (Fin I.n)) × Option (Fin I.n))) :
    scenReward I (protocol2 (tablePolicy L)) ≤ scenOPT I := by
  let k := fun j : Fin I.S.length => (I.S.get j).1.key
  let cs := fun j : Fin I.S.length => (I.S.get j).1.chains
  let p := fun j : Fin I.S.length => ((I.S.get j).2 : ℝ)
  obtain ⟨σ,_,_,_,hs⟩ := protocol2_optimal k cs p
    (fun j => by dsimp [p]; exact_mod_cast (hv.1 _ (List.get_mem ..)).le)
  have eq (π : KPolicy I.n) : scenReward I π = ∑ i, p i * runReward π {k i} (cs i) [] := by
    unfold scenReward
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (fun i h h' => by simp [p,k,cs])
  apply le_csSup (a := scenReward I (protocol2 (tablePolicy L)))
  · refine ⟨scenReward I (protocol2 σ),?_⟩
    rintro _ ⟨π,hπ,rfl⟩
    simpa only [eq] using hs π hπ
  · exact ⟨_,(KCGap.protocol_props _).1,rfl⟩

theorem solution (hP : PneNP) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∃ A : List Bool → List Bool, ScenApproxAlg (4063 / 4064 + δ) 0 A := by
  rintro ⟨A,hA,happrox⟩
  obtain ⟨e,he,he'⟩ := exists_rat_btwn (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
    (div_pos hδ (by linarith : 0 < δ + 2)))
  have he₁ : (e : ℝ) < 1 / 4 := he'.trans_le (min_le_left ..)
  have he₂ := (lt_div_iff₀ (show 0 < δ + 2 by linarith)).mp (he'.trans_le (min_le_right ..))
  let q : ℚ := (4063 + e) / 3048
  obtain ⟨T,hT,ht⟩ := policy_threshold_polytime q
  apply scenario_reward_gap hP e (by exact_mod_cast he) (by apply Rat.cast_lt (K := ℝ) |>.mp; push_cast; exact he₁)
  refine ⟨fun w => T (pairEnc w (A w)),polyTimeComputable_comp _ _ (pair_time A hA) hT,?_⟩
  intro I hv
  obtain ⟨L,hL,hr⟩ := happrox I hv
  dsimp only
  rw [hL]
  constructor
  · intro h
    apply (ht I L).2
    have hb := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4063/4064 + δ by linarith)
    dsimp only [q]
    push_cast at hb ⊢
    nlinarith
  · intro h ht'
    have hlow := (table_le I hv L).trans h
    have hq := (ht I L).1 ht'
    dsimp [q] at hq
    push_cast at hq hlow
    linarith
