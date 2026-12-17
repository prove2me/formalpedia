-- Prove2me | solution 1 for KeychainProblem.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:14:01.338575+00:00
-- url     : https://prove2.me/submissions/80868a3c-dbee-40a8-b326-e59de042923b

import Theorems.hex_4f.hex_ef.Thm_KeychainProblem_scenario_matching_exact
import Theorems.hex_8e.hex_d4.Thm_KeychainProblem_scenario_prefix_polytime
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

theorem solution (α ϵ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hϵ : 0 ≤ ϵ)
    (h : ∃ A : List Bool → List Bool, MWLMApproxAlg α ϵ A) :
    ∃ A : List Bool → List Bool, ScenApproxAlg α ϵ A := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨Φ,Ψ,hΦ,hΨ,hcode⟩ := scenario_prefix_polytime
  let f := A ∘ Φ
  refine ⟨fun x => Ψ (pairEnc x (f x)),polyTimeComputable_comp _ _ (pair_time f
    (polyTimeComputable_comp _ _ hΦ hA)) hΨ,?_⟩
  intro I hI
  obtain ⟨hv,ho,hm⟩ := scenario_matching_exact I hI
  obtain ⟨M,hM,he,hw⟩ := ha (ScenarioGraph.graph I) hv
  rw [ho] at hw
  refine ⟨ScenarioGraph.table I M,?_,?_⟩
  · change Ψ (pairEnc I.code.enc (A (Φ I.code.enc))) = _
    rw [(hcode I).1,he]
    exact (hcode I).2 M
  · exact hw.trans (hm M hM).le
