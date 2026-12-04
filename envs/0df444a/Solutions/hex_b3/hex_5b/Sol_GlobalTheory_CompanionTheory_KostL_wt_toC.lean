-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KostL.wt_toC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:11.659974+00:00
-- url     : https://prove2.me/submissions/5241fccd-72ff-4b03-8461-9fc1dc5adbd1

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfMapEq
import Definitions.hex_b2.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanishingKernelLeviReal
import Theorems.hex_22.hex_16.Thm_GlobalTheory_CompanionTheory_KostL_kpart_emb
import Theorems.hex_a2.hex_62.Thm_GlobalTheory_CompanionTheory_KostL_ppart_emb
import Theorems.hex_25.hex_eb.Thm_GlobalTheory_CompanionTheory_KostL_wtL_split
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KostL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.RealMult.Kost
open CompanionTheory.D.LK (Pos Cn Sup Wt bd lift allT Ft InN ev evK evd Ref key sg ann cre cpt wt om)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open Formalism.REAL (GlRel KHighest IsWeight etr)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.KostL
theorem _root_.solution {B : Finset (Lt n)} (hB : ∀ l ∈ B, l.1 = true) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    {τ : Fin n → ℝ} {x : Cq n V} (hx : WtL E1 E2 τ x) : Wt (allT n) (kA E1 E2) (τ - wtL B) (toC B x) := by
  intro c
  funext A
  have h := congrFun (hx c) (A.map embK ∪ B)
  change kA E1 E2 c c (x (A.map embK ∪ B)) + (wtL (A.map embK ∪ B) c : ℂ) • x (A.map embK ∪ B) =
    (τ c : ℂ) • x (A.map embK ∪ B) at h
  rw [wtL_split, kpart_emb hB, ppart_emb hB] at h
  change kA E1 E2 c c (x (A.map embK ∪ B)) + (wt (A.filter (cpt (allT n))) c : ℂ) • x (A.map embK ∪ B) =
    (((τ - wtL B) c : ℝ) : ℂ) • x (A.map embK ∪ B)
  rw [Finset.filter_true_of_mem (fun _ _ => rfl), Pi.sub_apply, Complex.ofReal_sub, sub_smul, eq_sub_iff_add_eq, add_assoc,
    ← add_smul, ← Complex.ofReal_add, h]
end GlobalTheory.CompanionTheory.KostL
