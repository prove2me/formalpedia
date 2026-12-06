-- Prove2me | solution 1 for PrecDTree.Main.observation_3_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:28:30.10349+00:00
-- url     : https://prove2.me/submissions/1626f62e-36da-4ee8-9526-2a702272b81f

import Mathlib
import Definitions.hex_90.hex_a0.Def_PrecDTree_Main_Sepcover
import Definitions.hex_b5.hex_b1.Def_PrecDTree_Main_Xi

set_option autoImplicit false

namespace PrecDTree.Main

namespace L34

variable {m : ℕ} {H : Type} [DecidableEq H]

theorem not_mem_U (T : Fin m → H → ℕ) (Hs : Finset H) (h : H) (hh : h ∈ Hs)
    (hn : h ∉ Uxi T Hs) (t : Fin m) : 3 * Hs.card < 4 * (block T Hs t (T t h)).card := by
  by_contra hc
  push Not at hc
  apply hn
  unfold Uxi coverUniverse
  rw [Finset.mem_biUnion]
  refine ⟨t, Finset.mem_univ _, ?_⟩
  unfold xi
  rw [Finset.mem_filter]
  exact ⟨hh, hc⟩

theorem out_unique (T : Fin m → H → ℕ) (Hs : Finset H) (hid : Identifiable T Hs)
    (h₁ h₂ : H) (h₁m : h₁ ∈ Hs) (h₂m : h₂ ∈ Hs) (h₁n : h₁ ∉ Uxi T Hs) (h₂n : h₂ ∉ Uxi T Hs) :
    h₁ = h₂ := by
  by_contra hne
  obtain ⟨t, ht⟩ := hid h₁ h₁m h₂ h₂m hne
  have a := not_mem_U T Hs h₁ h₁m h₁n t
  have b := not_mem_U T Hs h₂ h₂m h₂n t
  have hdisj : Disjoint (block T Hs t (T t h₁)) (block T Hs t (T t h₂)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [block, Finset.mem_filter] at hx1 hx2
    exact ht (hx1.2.symm.trans hx2.2)
  have hsub : block T Hs t (T t h₁) ∪ block T Hs t (T t h₂) ⊆ Hs :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

theorem main (T : Fin m → H → ℕ) (Hs : Finset H) (hid : Identifiable T Hs)
    (hn : 2 ≤ Hs.card) :
    (Hs.card : ℝ) - 1 ≤ ((Uxi T Hs).card : ℝ) ∧
      (4 : ℝ) / 5 * (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) := by
  have hout : (Hs \ Uxi T Hs).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_sdiff] at ha hb
    exact out_unique T Hs hid a b ha.1 hb.1 ha.2 hb.2
  have hin : (Hs ∩ Uxi T Hs).card ≤ (Uxi T Hs).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hsplit := Finset.card_sdiff_add_card_inter Hs (Uxi T Hs)
  have h1 : Hs.card ≤ (Uxi T Hs).card + 1 := by omega
  have h1r : (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) + 1 := by exact_mod_cast h1
  refine ⟨by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos (Hs \ Uxi T Hs).card with h0 | hpos
  · have : Hs.card ≤ (Uxi T Hs).card := by omega
    have : (Hs.card : ℝ) ≤ ((Uxi T Hs).card : ℝ) := by exact_mod_cast this
    have : (0 : ℝ) ≤ Hs.card := by positivity
    linarith
  · obtain ⟨h, hh⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_sdiff] at hh
    -- some other hypothesis
    obtain ⟨h', hh', hne⟩ : ∃ h' ∈ Hs, h' ≠ h := by
      by_contra hc
      push Not at hc
      have : Hs ⊆ {h} := fun x hx => Finset.mem_singleton.2 (hc x hx)
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨t, ht⟩ := hid h' hh' h hh.1 hne
    have a := not_mem_U T Hs h hh.1 hh.2 t
    have hsub : block T Hs t (T t h) ⊆ Hs.erase h' := by
      intro x hx
      simp only [block, Finset.mem_filter] at hx
      refine Finset.mem_erase.2 ⟨?_, hx.1⟩
      rintro rfl
      exact ht hx.2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hh'] at this
    have h5 : 5 ≤ Hs.card := by omega
    have h5r : (5 : ℝ) ≤ Hs.card := by exact_mod_cast h5
    linarith

end L34

end PrecDTree.Main

namespace PrecDTree.Main

namespace L36

variable {m : ℕ} {H : Type} [DecidableEq H]

theorem cov_mono (S : Fin m → Finset H) {C C' : Finset (Fin m)} (h : C ⊆ C') :
    cov S C ⊆ cov S C' := Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem mem_cov (T : Fin m → H → ℕ) (Hs : Finset H) (pre : List (Fin m)) (t : Fin m) (x : H)
    (ht : t ∈ pre) (hx : x ∈ xi T Hs t) : x ∈ cov (xi T Hs) pre.toFinset := by
  unfold cov
  rw [Finset.mem_biUnion]
  exact ⟨t, List.mem_toFinset.2 ht, hx⟩

theorem block_sub (T : Fin m → H → ℕ) {A B : Finset H} (h : A ⊆ B) (t : Fin m) (v : ℕ) :
    block T A t v ⊆ block T B t v := Finset.filter_subset_filter _ h

theorem walk (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ) (Hs : Finset H)
    (pre : List (Fin m)) (Hc : Finset H) (D : DTree m H) (S : List (Fin m))
    (hw : SepWalk T Hs.card pre Hc D S) :
    Hc ⊆ Hs → PrecClosedFrom le T pre Hc D →
      (∀ h ∈ Hs \ Hc, h ∈ cov (xi T Hs) pre.toFinset) →
      PrecClosedSeq le S ∧ Hs.card ≤ 4 * (cov (xi T Hs) S.toFinset).card := by
  induction hw with
  | stop pre Hc t c hsmall =>
    intro hsub hpc hcov
    simp only [PrecClosedFrom] at hpc
    refine ⟨hpc.1, ?_⟩
    have hpre : cov (xi T Hs) pre.toFinset ⊆ cov (xi T Hs) (pre ++ [t]).toFinset :=
      cov_mono _ (by intro x; simp only [List.mem_toFinset, List.mem_append]; exact Or.inl)
    by_cases hbig : Hs.card < 4 * (Hs \ Hc).card
    · have : Hs \ Hc ⊆ cov (xi T Hs) (pre ++ [t]).toFinset := fun h hh => hpre (hcov h hh)
      have := Finset.card_le_card this
      omega
    · push Not at hbig
      have hall : Hs ⊆ cov (xi T Hs) (pre ++ [t]).toFinset := by
        intro h hh
        by_cases hc : h ∈ Hc
        · refine mem_cov T Hs _ t h (by simp) ?_
          unfold xi
          rw [Finset.mem_filter]
          refine ⟨hh, ?_⟩
          have hb : block T Hs t (T t h) ⊆ block T Hc t (T t h) ∪ (Hs \ Hc) := by
            intro x hx
            simp only [block, Finset.mem_filter] at hx
            by_cases hxc : x ∈ Hc
            · exact Finset.mem_union_left _ (by simp only [block, Finset.mem_filter]; exact ⟨hxc, hx.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx.1, hxc⟩)
          have h1 := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
          have h2 := hsmall (T t h)
          omega
        · exact hpre (hcov h (Finset.mem_sdiff.2 ⟨hh, hc⟩))
      have := Finset.card_le_card hall
      omega
  | step pre Hc t c v S hmax hgt hrest ih =>
    intro hsub hpc hcov
    simp only [PrecClosedFrom] at hpc
    have hne : (block T Hc t v).Nonempty := by rw [← Finset.card_pos]; omega
    refine ih ((block_sub T hsub t v).trans (Finset.filter_subset _ _)) (hpc.2 v hne) ?_
    intro h hh
    rw [Finset.mem_sdiff] at hh
    have hpre : cov (xi T Hs) pre.toFinset ⊆ cov (xi T Hs) (pre ++ [t]).toFinset :=
      cov_mono _ (by intro x; simp only [List.mem_toFinset, List.mem_append]; exact Or.inl)
    by_cases hc : h ∈ Hc
    · -- `h` leaves the path here: `T t h ≠ v`
      have hv : T t h ≠ v := fun e => hh.2 (by simp only [block, Finset.mem_filter]; exact ⟨hc, e⟩)
      refine mem_cov T Hs _ t h (by simp) ?_
      unfold xi
      rw [Finset.mem_filter]
      refine ⟨hh.1, ?_⟩
      have hdisj : Disjoint (block T Hs t (T t h)) (block T Hs t v) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [block, Finset.mem_filter] at hx1 hx2
        exact hv (hx1.2.symm.trans hx2.2)
      have hu : block T Hs t (T t h) ∪ block T Hs t v ⊆ Hs :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h1 := Finset.card_le_card hu
      rw [Finset.card_union_of_disjoint hdisj] at h1
      have h2 := Finset.card_le_card (block_sub T hsub t v)
      omega
    · exact hpre (hcov h (Finset.mem_sdiff.2 ⟨hh.1, hc⟩))

theorem seq_set (le : Fin m → Fin m → Prop) (hle : IsPartialOrderRel le) (S : List (Fin m))
    (hS : PrecClosedSeq le S) : PrecClosedSet le S.toFinset := by
  intro x hx y hy
  rw [List.mem_toFinset] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  by_cases hyx : y = S[i]
  · rw [hyx]; exact List.getElem_mem _
  · obtain ⟨j, _, hj⟩ := hS ⟨i, hi⟩ y hy hyx
    rw [← hj]
    exact List.getElem_mem _

theorem main (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ) (Hs : Finset H)
    (hle : IsPartialOrderRel le) (D : DTree m H) (hD : IsOptimalW le T Hs D) (S : List (Fin m))
    (hS : IsSepcover T Hs D S) (Cstar : Finset (Fin m))
    (hC : IsPCSCOptimal le (xi T Hs) (1 / 4 : ℝ) Cstar) :
    Cstar.card ≤ S.length := by
  obtain ⟨hseq, hcard⟩ := walk le T Hs [] Hs D S hS subset_rfl hD.1.2 (by simp)
  have hU : Uxi T Hs ⊆ Hs := by
    unfold Uxi coverUniverse
    exact Finset.biUnion_subset.2 fun t _ => Finset.filter_subset _ _
  have hfeas : PCSCFeasible le (xi T Hs) (1 / 4 : ℝ) S.toFinset := by
    refine ⟨seq_set le hle S hseq, ?_⟩
    have h1 := Finset.card_le_card hU
    have h2 : (coverUniverse (xi T Hs)).card ≤ 4 * (cov (xi T Hs) S.toFinset).card := by
      have : coverUniverse (xi T Hs) = Uxi T Hs := rfl
      rw [this]; omega
    have h3 : ((coverUniverse (xi T Hs)).card : ℝ) ≤ 4 * ((cov (xi T Hs) S.toFinset).card : ℝ) := by
      exact_mod_cast h2
    linarith
  exact (hC.2 _ hfeas).trans (List.toFinset_card_le S)

end L36

end PrecDTree.Main

namespace PrecDTree.Main

namespace O37

variable {m : ℕ} {H : Type} [DecidableEq H]

theorem path_le (T : Fin m → H → ℕ) (Hs : Finset H) (β : ℝ) :
    ∀ (L : List (Fin m)) (Hc : Finset H), callPathCost T Hs β Hc L ≤ L.length
  | [], Hc => by simp [callPathCost]
  | t :: L, Hc => by
    unfold callPathCost
    split_ifs with h
    · have := path_le T Hs β L (block T Hs t h.choose)
      have := path_le T Hs β L (block T Hc t h.choose)
      simp only [List.length_cons]; omega
    · simp

theorem no_walk_leaf (T : Fin m → H → ℕ) (n : ℕ) (pre : List (Fin m)) (Hc : Finset H) (h : H)
    (S : List (Fin m)) (hw : SepWalk T n pre Hc (.leaf h) S) : False := by
  cases hw

theorem main (le : Fin m → Fin m → Prop) (T : Fin m → H → ℕ) (Hs : Finset H)
    (hle : IsPartialOrderRel le) (hid : Identifiable T Hs) (hne : Hs.Nonempty) (α β : ℝ)
    (C : Finset (Fin m)) (hC : IsBicriteria le (xi T Hs) (1 / 4 : ℝ) α β C)
    (L : List (Fin m)) (hL : IsTopoOrder le C L) (D : DTree m H) (hD : IsOptimalW le T Hs D)
    (S : List (Fin m)) (hS : IsSepcover T Hs D S) :
    (callPathCost T Hs β Hs L : ℝ) ≤ α * (S.length : ℝ) := by
  -- S's tests form a feasible solution, so OPT_PCSC ≤ |S|
  obtain ⟨hseq, hcard⟩ := L36.walk le T Hs [] Hs D S hS subset_rfl hD.1.2 (by simp)
  have hU : Uxi T Hs ⊆ Hs := by
    unfold Uxi coverUniverse
    exact Finset.biUnion_subset.2 fun t _ => Finset.filter_subset _ _
  have hfeas : PCSCFeasible le (xi T Hs) (1 / 4 : ℝ) S.toFinset := by
    refine ⟨L36.seq_set le hle S hseq, ?_⟩
    have h1 := Finset.card_le_card hU
    have h2 : (coverUniverse (xi T Hs)).card ≤ 4 * (cov (xi T Hs) S.toFinset).card := by
      have : coverUniverse (xi T Hs) = Uxi T Hs := rfl
      rw [this]; omega
    have h3 : ((coverUniverse (xi T Hs)).card : ℝ) ≤
        4 * ((cov (xi T Hs) S.toFinset).card : ℝ) := by exact_mod_cast h2
    linarith
  have hopt : pcscOpt le (xi T Hs) (1 / 4 : ℝ) ≤ S.length :=
    (Nat.sInf_le (show S.toFinset.card ∈
      {c | ∃ C : Finset (Fin m), PCSCFeasible le (xi T Hs) (1 / 4 : ℝ) C ∧ C.card = c} from
        ⟨_, hfeas, rfl⟩)).trans (List.toFinset_card_le S)
  -- |L| = |C|
  have hLC : L.length = C.card := by
    rw [← hL.2.1, List.toFinset_card_of_nodup hL.1]
  have hpath := path_le T Hs β L Hs
  have hpathR : (callPathCost T Hs β Hs L : ℝ) ≤ (C.card : ℝ) := by
    exact_mod_cast hLC ▸ hpath
  have hCα := hC.2.2
  -- OPT_PCSC ≥ 1, hence α ≥ 0
  have hopt1 : 1 ≤ pcscOpt le (xi T Hs) (1 / 4 : ℝ) := by
    by_contra h0
    push Not at h0
    have h0' : pcscOpt le (xi T Hs) (1 / 4 : ℝ) = 0 := by omega
    have hmem : pcscOpt le (xi T Hs) (1 / 4 : ℝ) ∈
        {c | ∃ C : Finset (Fin m), PCSCFeasible le (xi T Hs) (1 / 4 : ℝ) C ∧ C.card = c} :=
      Nat.sInf_mem ⟨_, _, hfeas, rfl⟩
    obtain ⟨C0, hC0, hc0⟩ := hmem
    rw [h0', Finset.card_eq_zero] at hc0
    subst hc0
    have hUe : (Uxi T Hs).card = 0 := by
      have h := hC0.2
      have : cov (xi T Hs) (∅ : Finset (Fin m)) = ∅ := by simp [cov]
      rw [this, Finset.card_empty] at h
      have : coverUniverse (xi T Hs) = Uxi T Hs := rfl
      rw [this] at h
      have h0 : (0 : ℝ) ≤ ((Uxi T Hs).card : ℝ) := by positivity
      have : ((Uxi T Hs).card : ℝ) = 0 := by push_cast at h; linarith
      exact_mod_cast this
    -- so |H| ≤ 1
    have hH : Hs.card ≤ 1 := by
      by_contra h2
      push Not at h2
      have := (L34.main T Hs hid h2).2
      rw [hUe] at this
      have : (0 : ℝ) < Hs.card := by exact_mod_cast (show 0 < Hs.card by omega)
      push_cast at *
      linarith
    obtain ⟨h, hh⟩ := hne
    have hsing : Hs = {h} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hh, fun x hx => Finset.card_le_one.1 hH x hx h hh⟩
    -- the optimal tree is a leaf
    have hleafPC : IsPCTree le T Hs (.leaf h) := ⟨hsing, trivial⟩
    have hc := hD.2 _ hleafPC
    have hc0 : costW T Hs (.leaf h) = 0 := by simp [costW, cost, tests]
    rw [hc0] at hc
    cases D with
    | leaf h' => exact no_walk_leaf T _ _ _ _ _ hS
    | node t c =>
      have : cost T (.node t c) h ≤ costW T Hs (.node t c) := Finset.le_sup (f := cost T _) hh
      simp [cost, tests] at this
      omega
  have hoptR : (1 : ℝ) ≤ (pcscOpt le (xi T Hs) (1 / 4 : ℝ) : ℝ) := by exact_mod_cast hopt1
  have hα : 0 ≤ α := by
    by_contra ha
    push Not at ha
    have : α * (pcscOpt le (xi T Hs) (1 / 4 : ℝ) : ℝ) < 0 := mul_neg_of_neg_of_pos ha (by linarith)
    have : (0 : ℝ) ≤ C.card := by positivity
    linarith
  have hoptS : (pcscOpt le (xi T Hs) (1 / 4 : ℝ) : ℝ) ≤ (S.length : ℝ) := by exact_mod_cast hopt
  calc (callPathCost T Hs β Hs L : ℝ) ≤ C.card := hpathR
    _ ≤ α * (pcscOpt le (xi T Hs) (1 / 4 : ℝ) : ℝ) := hCα
    _ ≤ α * (S.length : ℝ) := mul_le_mul_of_nonneg_left hoptS hα

end O37

end PrecDTree.Main

open PrecDTree.Main in
theorem solution {m : ℕ} {H : Type} [DecidableEq H] (le : Fin m → Fin m → Prop)
    (T : Fin m → H → ℕ) (Hs : Finset H) (hle : IsPartialOrderRel le) (hid : Identifiable T Hs)
    (hne : Hs.Nonempty) (α β : ℝ) (hβ : 1 ≤ β) (C : Finset (Fin m))
    (hC : IsBicriteria le (xi T Hs) (1 / 4 : ℝ) α β C) (L : List (Fin m))
    (hL : IsTopoOrder le C L) (D : DTree m H) (hD : IsOptimalW le T Hs D) (S : List (Fin m))
    (hS : IsSepcover T Hs D S) :
    (callPathCost T Hs β Hs L : ℝ) ≤ α * (S.length : ℝ) :=
  O37.main le T Hs hle hid hne α β C hC L hL D hD S hS

#print axioms solution
