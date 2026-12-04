-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.eq_of_redFG_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:20.300481+00:00
-- url     : https://prove2.me/submissions/6a0b2a87-3605-4d69-ae93-d3bf243c97f1

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_d0.hex_27.Thm_Formalism_L2_Col_GSD_stab_inj
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_FramedForms_incl_injective
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_FramedForms_stab_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {g g' : FrmG Λ (levRedFam Θ)} {p : DecoF X.E n ST SG Q} (h : g • p = g' • p)
    (e : redFG Λ Θ g = redFG Λ Θ g') : g = g' := by
  have h1 : (g'⁻¹ * g) • p = p := by rw [mul_smul, h, inv_smul_smul]
  have e1 : redFG Λ Θ (g'⁻¹ * g) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h2 : FrmG.incl Λ (levRedFam Θ) (g'⁻¹ * g) = FrmG.incl Λ (levRedFam Θ) 1 := by
    refine GlobalTheory.FramedForms.stab_inj p h1 (one_smul (FrmG Λ (levRedFam Θ)) p) (congrArg (fun x : FormG (Λ.glue Θ).inv => x.1) e1) ?_
    funext w
    exact (redGQ_of_mem ((g'⁻¹ * g).2.1.1, (g'⁻¹ * g).2.2.1) (inLeft Q w) w.2).symm.trans
      (congrFun (congrArg (fun x => x.2.1) e1) (inLeft Q w))
  exact (inv_mul_eq_one.1 (GlobalTheory.FramedForms.incl_injective Λ _ h2)).symm
end GlobalTheory.Mem.Col2
