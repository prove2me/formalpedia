-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.res_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:13:12.633189+00:00
-- url     : https://prove2.me/submissions/a29c7564-8003-49ee-a684-67a7439ff506

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
import Theorems.hex_a7.hex_c9.Thm_GlobalTheory_CompanionTheory_AffOmP_sq_tau_id
import Theorems.hex_33.hex_40.Thm_GlobalTheory_CompanionTheory_AffOmP_inU_eq
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
open GlobalTheory.CompanionTheory.GrForm
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution (V : Z.Opens) (a j : ℕ) (h : SS q 1 (a + 1) V ≤ inU q V) :
    Function.Bijective ((resU (G q a) h).pull j) := by
  have key : ∀ (U : ObjectProperty (Thick (smFun Z q)))
      (hU : U = St (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ {V})
      (h : SS q 1 (a + 1) V ≤ U), Function.Bijective ((resU (G q a) h).pull j) := by
    intro U hU h
    subst hU
    have hb := Pb.refl (γ := dividedPowersBot K) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ 1 (a + 1) (Or.inl ⟨rfl, rfl⟩) {V} h
      (a : ℤ) ((a : ℤ) + 1) (by push_cast; exact le_rfl) j
    have e : (((resU (G q a) h).pull j : _ → _)) = (((Pb.incl h).sq (Pb.incl_fil h (a : ℤ)) (Pb.incl_fil h ((a : ℤ) + 1))).pull j : _ → _) := by
      funext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      funext s
      refine Subtype.ext ?_
      exact (sq_tau_id q h _ _ _ _).symm
    rw [e]
    exact hb
  exact key _ (inU_eq q V) h
end GlobalTheory.CompanionTheory.AffOmP
