-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlatRes.all_flat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:18:43.251702+00:00
-- url     : https://prove2.me/submissions/b96c53d2-46ca-405f-8c18-efbfd88785f4

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_4e.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocVan
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_94.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelRestrictionBijective
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_8f.hex_c0.Thm_CrystallineSemistableComparison_Pb_zar
import Theorems.hex_68.hex_37.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_top
import Theorems.hex_a5.hex_87.Thm_GlobalTheory_CompanionTheory_FlatRes_glue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG GlobalTheory.CompanionTheory.DisoHm
noncomputable section
namespace GlobalTheory.CompanionTheory.FlatRes
section Glue
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {X : Scheme.{0}}
  {γ : DividedPowers I} {p : ℕ} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
end Glue
end GlobalTheory.CompanionTheory.FlatRes
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlatRes
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {X : Scheme.{0}}
  {γ : DividedPowers I} {p : ℕ} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
theorem solution (hp : p ≠ 0) (hn : IsNilpotent (p : R)) (U : Cov q) (j : ℕ) :
    Function.Bijective ((incl (st_le (γ := γ) (p := p) (q := q) (κ := κ) {⊤})).o.pull j) := by
  have hUs : sSup (Set.range U.U) = ⊤ := by
    rw [sSup_range]
    exact U.cover
  have hc : ∀ W ∈ ({⊤} : Set X.Opens), W ≤ sSup (Set.range U.U) := fun W _ => by
    rw [hUs]
    exact le_top
  have hfa : St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ (Set.range U.U) ≤ St ⊤ {⊤} := fun T hT => ⟨hT.1, ⊤, rfl, inU_top T⟩
  have hff : St (γ := γ) (p := p) (q := q) (κ := κ) FlatT (Set.range U.U) ≤ St FlatT {⊤} := fun T hT => ⟨hT.1, ⊤, rfl, inU_top T⟩
  have za := (zar (γ := γ) (p := p) (q := q) (κ := κ) ⊤ (Or.inr ⟨hp, Or.inl rfl⟩) (Set.range U.U) {⊤} hfa hc j).2.2
  have zf := (zar (γ := γ) (p := p) (q := q) (κ := κ) FlatT (Or.inr ⟨hp, Or.inr rfl⟩) (Set.range U.U) {⊤} hff hc j).2.2
  have g := glue (γ := γ) (κ := κ) hp hn U j
  refine (Function.Bijective.of_comp_iff' zf _).1 ?_
  have e : ⇑((incl hff).o.pull j) ∘ ⇑((incl (st_le (γ := γ) (p := p) (q := q) (κ := κ) {⊤})).o.pull j) =
      ⇑((incl (st_le (γ := γ) (p := p) (q := q) (κ := κ) (Set.range U.U))).o.pull j) ∘ ⇑((incl hfa).o.pull j) := by
    funext x
    obtain ⟨a, ha, rfl⟩ := CrystallineSemistableComparison.CechClassBoundaries.clsSurj x
    rfl
  rw [e]
  exact g.comp za
