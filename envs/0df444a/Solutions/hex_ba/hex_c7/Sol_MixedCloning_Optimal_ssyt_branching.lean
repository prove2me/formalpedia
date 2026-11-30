-- Prove2me | solution 1 for MixedCloning.Optimal.ssyt_branching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:09.795407+00:00
-- url     : https://prove2.me/submissions/6e760b6a-2b77-41c6-bf5b-a3d6cdd49785

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
namespace HCF


theorem mem_diagramsInBox (h w : ℕ) (M : YoungDiagram) :
    M ∈ diagramsInBox h w ↔ ∀ c ∈ M.cells, c.1 < h ∧ c.2 < w := by
  unfold diagramsInBox
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hM⟩
    split_ifs at hM with hs
    · rw [Finset.mem_singleton] at hM
      subst hM
      intro c hc
      have := Finset.mem_powerset.mp hS hc
      simpa [Finset.mem_product] using this
    · simp at hM
  · intro hc
    refine ⟨M.cells, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro c hcM
      simpa [Finset.mem_product] using hc c hcM
    · rw [dif_pos M.isLowerSet]
      exact Finset.mem_singleton.mpr rfl

theorem mem_cells_iff {μ : YoungDiagram} (i j : ℕ) : (i, j) ∈ μ.cells ↔ j < μ.rowLen i := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]

theorem rowLen_le_of_subset {M L : YoungDiagram} (i : ℕ)
    (h : ∀ j, (i, j) ∈ M.cells → (i, j) ∈ L.cells) : M.rowLen i ≤ L.rowLen i := by
  by_contra hc
  push Not at hc
  have h1 : (i, L.rowLen i) ∈ M.cells := (mem_cells_iff _ _).mpr hc
  have h2 := (mem_cells_iff _ _).mp (h _ h1)
  exact lt_irrefl _ h2

theorem ssyt_mono {L : YoungDiagram} {t : ℕ} {T : Cell L → Fin t} (hT : IsSSYT L t T)
    (a b : Cell L) (h1 : a.1.1 ≤ b.1.1) (h2 : a.1.2 ≤ b.1.2) : T a ≤ T b := by
  have hm : (a.1.1, b.1.2) ∈ L.cells :=
    L.isLowerSet (show (a.1.1, b.1.2) ≤ b.1 from Prod.mk_le_mk.mpr ⟨h1, le_rfl⟩) b.2
  let c : Cell L := ⟨(a.1.1, b.1.2), hm⟩
  have e1 : T a ≤ T c := hT.1 a c rfl h2
  have e2 : T c ≤ T b := by
    rcases h1.lt_or_eq with h | h
    · exact (hT.2 c b rfl h).le
    · have : c = b := Subtype.ext (Prod.ext h rfl)
      rw [this]
  exact e1.trans e2

theorem ssyt_row_bound {L : YoungDiagram} {t : ℕ} {T : Cell L → Fin t} (hT : IsSSYT L t T) :
    ∀ (i : ℕ) (c : Cell L), c.1.1 = i → i ≤ (T c).val := by
  intro i
  induction i with
  | zero => intros; exact Nat.zero_le _
  | succ i ih =>
    intro c hc
    have hle : i ≤ c.1.1 := by omega
    have hm : (i, c.1.2) ∈ L.cells :=
      L.isLowerSet (show (i, c.1.2) ≤ c.1 from Prod.mk_le_mk.mpr ⟨hle, le_rfl⟩) c.2
    have h1 := ih ⟨(i, c.1.2), hm⟩ rfl
    have h2 := hT.2 ⟨(i, c.1.2), hm⟩ c rfl (by simp only; omega)
    have h3 : (T ⟨(i, c.1.2), hm⟩).val < (T c).val := h2
    omega

/-- The cells of an SSYT with entries `< d`. -/
def low (L : YoungDiagram) (d : ℕ) (T : Cell L → Fin (d+1)) (hT : IsSSYT L (d+1) T) :
    YoungDiagram where
  cells := L.cells.filter fun c => ∃ h : c ∈ L.cells, (T ⟨c, h⟩).val < d
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨haL, h, hlt⟩ := ha
    have hbL : b ∈ L.cells := L.isLowerSet hab haL
    refine ⟨hbL, hbL, ?_⟩
    have := ssyt_mono hT ⟨b, hbL⟩ ⟨a, h⟩ (Prod.mk_le_mk.mp hab).1 (Prod.mk_le_mk.mp hab).2
    have h2 : (T ⟨b, hbL⟩).val ≤ (T ⟨a, h⟩).val := this
    omega

theorem mem_low {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin (d+1)} {hT : IsSSYT L (d+1) T}
    (c : ℕ × ℕ) : c ∈ (low L d T hT).cells ↔ ∃ h : c ∈ L.cells, (T ⟨c, h⟩).val < d := by
  show c ∈ L.cells.filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨h, h'⟩
    exact ⟨h, h, h'⟩

theorem low_mem_branches (L : YoungDiagram) (d : ℕ) (T : Cell L → Fin (d+1))
    (hT : IsSSYT L (d+1) T) : low L d T hT ∈ branches d L := by
  unfold branches
  rw [Finset.mem_filter, mem_diagramsInBox]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ hc
    obtain ⟨h, hlt⟩ := (mem_low _).mp hc
    have hb := ssyt_row_bound hT i ⟨(i, j), h⟩ rfl
    have hj := (mem_cells_iff i j).mp h
    have := L.rowLen_anti 0 i (Nat.zero_le _)
    constructor
    · simp only; omega
    · simp only; omega
  · intro i
    constructor
    · by_contra hc
      push Not at hc
      have hL : (i+1, (low L d T hT).rowLen i) ∈ L.cells := (mem_cells_iff _ _).mpr hc
      have hL' : (i, (low L d T hT).rowLen i) ∈ L.cells :=
        L.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, le_rfl⟩) hL
      have hlt := hT.2 ⟨_, hL'⟩ ⟨_, hL⟩ rfl (by simp only; omega)
      have hlt' : (T ⟨_, hL'⟩).val < (T ⟨_, hL⟩).val := hlt
      have hle := (T ⟨_, hL⟩).isLt
      have hm : (i, (low L d T hT).rowLen i) ∈ (low L d T hT).cells :=
        (mem_low _).mpr ⟨hL', by omega⟩
      exact lt_irrefl _ ((mem_cells_iff _ _).mp hm)
    · apply rowLen_le_of_subset
      intro j hj
      exact ((mem_low _).mp hj).1

theorem sub_of_branch {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) {c : ℕ × ℕ}
    (hc : c ∈ M.cells) : c ∈ L.cells := by
  obtain ⟨i, j⟩ := c
  have h := ((Finset.mem_filter.mp hM).2 i).2
  rw [mem_cells_iff] at hc ⊢
  omega

/-- Extend an SSYT of `M` with entries in `Fin d` by `d` on `L \ M`. -/
def ext (d : ℕ) (L M : YoungDiagram) (S : Cell M → Fin d) : Cell L → Fin (d+1) :=
  fun c => if h : c.1 ∈ M.cells then (S ⟨c.1, h⟩).castSucc else Fin.last d

theorem ext_ssyt {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) {S : Cell M → Fin d}
    (hS : IsSSYT M d S) : IsSSYT L (d+1) (ext d L M S) := by
  have hint := (Finset.mem_filter.mp hM).2
  constructor
  · intro a b hab hab2
    unfold ext
    by_cases hb : b.1 ∈ M.cells
    · have ha : a.1 ∈ M.cells :=
        M.isLowerSet (Prod.mk_le_mk.mpr ⟨hab.le, hab2⟩) hb
      rw [dif_pos ha, dif_pos hb]
      exact Fin.castSucc_le_castSucc_iff.mpr (hS.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab hab2)
    · rw [dif_neg hb]
      exact Fin.le_last _
  · intro a b hab hab2
    unfold ext
    by_cases hb : b.1 ∈ M.cells
    · have ha : a.1 ∈ M.cells :=
        M.isLowerSet (Prod.mk_le_mk.mpr ⟨hab2.le, hab.le⟩) hb
      rw [dif_pos ha, dif_pos hb]
      exact Fin.castSucc_lt_castSucc_iff.mpr (hS.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab hab2)
    · rw [dif_neg hb]
      by_cases ha : a.1 ∈ M.cells
      · rw [dif_pos ha]
        exact Fin.castSucc_lt_last _
      · exfalso
        apply ha
        obtain ⟨⟨i, j⟩, haL⟩ := a
        obtain ⟨⟨i', j'⟩, hbL⟩ := b
        simp only at hab hab2 ha ⊢
        have h1 : (i+1, j) ∈ L.cells :=
          L.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hbL
        rw [mem_cells_iff] at h1 ⊢
        have := (hint i).1
        omega

theorem low_ext {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) {S : Cell M → Fin d}
    (hS : IsSSYT M d S) : low L d (ext d L M S) (ext_ssyt hM hS) = M := by
  apply YoungDiagram.ext
  ext c
  rw [mem_low]
  constructor
  · rintro ⟨h, hlt⟩
    by_contra hc
    unfold ext at hlt
    rw [dif_neg hc] at hlt
    simp at hlt
  · intro hc
    refine ⟨sub_of_branch hM hc, ?_⟩
    unfold ext
    rw [dif_pos hc]
    simp

def fiberEquiv (d : ℕ) (L M : YoungDiagram) (hM : M ∈ branches d L) :
    {T : {T : Cell L → Fin (d+1) // IsSSYT L (d+1) T} // low L d T.1 T.2 = M} ≃
      {S : Cell M → Fin d // IsSSYT M d S} where
  toFun T := ⟨fun c => ⟨(T.1.1 ⟨c.1, sub_of_branch hM c.2⟩).val, by
      have h : c.1 ∈ (low L d T.1.1 T.1.2).cells := by rw [T.2]; exact c.2
      obtain ⟨_, h'⟩ := (mem_low _).mp h
      exact h'⟩, by
      constructor
      · intro a b h1 h2
        exact T.1.2.1 ⟨a.1, sub_of_branch hM a.2⟩ ⟨b.1, sub_of_branch hM b.2⟩ h1 h2
      · intro a b h1 h2
        exact T.1.2.2 ⟨a.1, sub_of_branch hM a.2⟩ ⟨b.1, sub_of_branch hM b.2⟩ h1 h2⟩
  invFun S := ⟨⟨ext d L M S.1, ext_ssyt hM S.2⟩, low_ext hM S.2⟩
  left_inv T := by
    obtain ⟨⟨T, hT⟩, hTM⟩ := T
    apply Subtype.ext
    apply Subtype.ext
    funext c
    simp only
    unfold ext
    by_cases hc : c.1 ∈ M.cells
    · rw [dif_pos hc]
      apply Fin.ext
      simp
    · rw [dif_neg hc]
      have : ¬ c.1 ∈ (low L d T hT).cells := by rw [hTM]; exact hc
      rw [mem_low] at this
      push Not at this
      have h1 : d ≤ (T c).val := this c.2
      apply Fin.ext
      have h2 := (T c).isLt
      simp only [Fin.val_last]
      omega
  right_inv S := by
    obtain ⟨S, hS⟩ := S
    apply Subtype.ext
    funext c
    apply Fin.ext
    simp [ext]

theorem branching (d : ℕ) (L : YoungDiagram) :
    schurCount L (d+1) = ∑ M ∈ branches d L, schurCount M d := by
  unfold schurCount
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun T : {T : Cell L → Fin (d+1) // IsSSYT L (d+1) T} =>
      low L d T.1 T.2) (t := branches d L) (fun T _ => low_mem_branches L d T.1 T.2)]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (fiberEquiv d L M hM)

end HCF
end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (d : ℕ) (L : YoungDiagram) :
    schurCount L (d+1) = ∑ M ∈ branches d L, schurCount M d :=
  MixedCloning.Optimal.HCF.branching d L
