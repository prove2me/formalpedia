-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReductionFirstChern.coc_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:51.300148+00:00
-- url     : https://prove2.me/submissions/79ad2b70-6b04-4ab8-99da-4e2e34a20a27

import Mathlib
import Definitions.hex_2b.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_IsFirstChernThickening
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_8e.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCrystallineLiftStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
import Definitions.hex_0d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueChernClassNilpotentBase
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernClassReductionCompatible
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientReductionFirstChernClassTateTwist
import Theorems.hex_6d.hex_5a.Thm_GlobalTheory_CompanionTheory_ReductionFirstChern_dlog_red
import Theorems.hex_11.hex_2f.Thm_GlobalTheory_CompanionTheory_ReductionFirstChern_factorial_quot
import Theorems.hex_ec.hex_9d.Thm_GlobalTheory_CompanionTheory_ReductionFirstChern_r_red
import Theorems.hex_dd.hex_f2.Thm_GlobalTheory_CompanionTheory_ReductionFirstChern_r_sub
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReductionFirstChern
open GlobalTheory.CompanionTheory.CocCls
variable {O A R : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R]
  {I : Ideal A} {γ : DividedPowers I} {J : Ideal R} {δ : DividedPowers J} {κ : O →+* R ⧸ J} {l n : ℕ}
  (d : RedIn δ κ γ l n) {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {s : ℕ} {𝒱 : Set X.Opens}
  {C : Type 1} [Category.{0} C] (g : C ⥤ (TS γ q l s 𝒱).FullSubcategory) {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ReductionFirstChern
theorem _root_.solution {Λ : Type} [CommRing Λ] (c : Λ →+* R)
    (Lf : B.CLift (q := q) (b := nlBase A I γ 0) (ht := rfl) (κ := κA O I) (g ⋙ (TS γ q l s 𝒱).ι) D)
    (σ : ComposableArrows C 2) :
    B.CLift.coc (redLift d g Lf) c (l * n) σ =
      Ideal.Quotient.mk (lnT (g.obj (σ.obj (Fin.last 2))).obj l n) (B.CLift.coc Lf (RingHom.id A) s σ) := by
  have e1 := dlog_red (redδ_dp (g.obj (σ.obj (Fin.last 2))).obj (g.obj (σ.obj (Fin.last 2))).property.1 n) (s := s) (N := l * n)
    (g.obj (σ.obj (Fin.last 2))).property.1.1 (fun k hk => factorial_quot d.hl n k hk) (r_sub g Lf σ)
  exact (congrArg _ (r_red d g Lf σ)).trans e1.symm
end GlobalTheory.CompanionTheory.ReductionFirstChern
