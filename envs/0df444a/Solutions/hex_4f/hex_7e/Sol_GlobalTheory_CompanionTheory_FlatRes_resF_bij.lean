-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlatRes.resF_bij
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:49:30.696729+00:00
-- url     : https://prove2.me/submissions/aea7a214-b239-4bbe-813c-63795b348087

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_4e.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocVan
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_94.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothModelRestrictionBijective
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Theorems.hex_1b.hex_c8.Thm_CrystallineSemistableComparison_CechClassBoundaries_clsSurj
import Theorems.hex_28.hex_2e.Thm_CrystallineSemistableComparison_P_mapH_bij
import Theorems.hex_68.hex_37.Thm_GlobalTheory_CompanionTheory_DisoHm_inU_top
import Theorems.hex_87.hex_94.Thm_GlobalTheory_CompanionTheory_FlatRes_all_flat
import Theorems.hex_8c.hex_8c.Thm_GlobalTheory_CompanionTheory_FlatRes_nil_l
import Theorems.hex_c4.hex_7a.Thm_GlobalTheory_CompanionTheory_FlatRes_scM_bij
import Theorems.hex_93.hex_66.Thm_GlobalTheory_CompanionTheory_FlatRes_st_top_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1600000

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
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O] {X : Scheme.{0}}
set_option maxHeartbeats 1600000
theorem solution (q : X ⟶ Spec (CommRingCat.of O)) (ρ : O →+* k) (U : Cov q) (m j : ℕ) :
    Function.Bijective (resF l (B.schFn q) ρ m j) := by
  have hp : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have ho := all_flat (γ := Wc.pd l k m) (κ := (Wc.res l k m).comp ρ) hp (nil_l k m) U j
  have key : Function.Bijective ((CH.Mor.restrict (Wc.OM l (B.schFn q) ρ m)
      (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) FlatT {⊤}).ι).pull j) := by
    have r1 : Function.Bijective ((CH.Mor.restrict (Wc.OM l (B.schFn q) ρ m)
        (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) ⊤ {⊤}).ι).pull j) :=
      CrystallineSemistableComparison.P.mapH_bij _ (GlobalTheory.CompanionTheory.CosieveBC.restrict_bij _ (fun T => ⟨trivial, ⊤, rfl, inU_top T⟩)) j
    have c1 := scM_bij q ρ m (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) ⊤ {⊤}) j
    have c2 := scM_bij q ρ m (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) FlatT {⊤}) j
    refine (Function.Bijective.of_comp_iff' c2 _).1 ?_
    have e : ⇑((scM q ρ m (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) FlatT {⊤})).pull j) ∘
        ⇑((CH.Mor.restrict (Wc.OM l (B.schFn q) ρ m)
          (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) FlatT {⊤}).ι).pull j) =
        ⇑((incl (st_le (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) {⊤})).o.pull j) ∘
        ⇑((scM q ρ m (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) ⊤ {⊤})).pull j) ∘
        ⇑((CH.Mor.restrict (Wc.OM l (B.schFn q) ρ m)
          (St (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) ⊤ {⊤}).ι).pull j) := by
      funext x
      obtain ⟨a, ha, rfl⟩ := CrystallineSemistableComparison.CechClassBoundaries.clsSurj x
      rfl
    rw [e]
    exact ho.comp (c1.comp r1)
  have e2 := st_top_eq (γ := Wc.pd l k m) (p := l) (q := q) (κ := (Wc.res l k m).comp ρ) FlatT
  exact (congrArg (fun Q : ObjectProperty (Thick (Wc.L l (B.schFn q) ρ m)) =>
    Function.Bijective ((CH.Mor.restrict (Wc.OM l (B.schFn q) ρ m) Q.ι).pull j)) e2).mp key
