-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.common_eps_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:10.6065+00:00
-- url     : https://prove2.me/submissions/070131cc-dd82-4221-9d81-6e22e072f41c

import Definitions.hex_16.hex_56.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PicMemUclsC
import Definitions.hex_00.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormZeroEqSlotPairingOfLe
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
import Theorems.hex_66.hex_87.Thm_Formalism_FourierDecayAlt_P_PBF_nice_mono
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_e2.hex_18.Thm_Formalism_FourierDecayAlt_P_JCx2_exists_common_eps
import Theorems.hex_7e.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBF_cpt_nice_bsr
import Theorems.hex_ca.hex_75.Thm_Formalism_FourierDecayAlt_P_TLB_nice_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq)
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → B.Mat k r → (Wq →L[ℂ] Wp)) (x' : ι' → B.Mat k r → (Wq →L[ℂ] Wp))
    (hx : ∀ e, KB.CptCoef Bs (x e)) (hx' : ∀ e, KB.CptCoef Bs (x' e)) :
    ∃ ε, 0 < ε ∧ ∃ R, (∀ e, JC.NiceCoef Bs ε (x e)) ∧ (∀ e, BSR R (x e)) ∧ (∀ e, JC.NiceCoef Bs ε (x' e)) ∧
      (∀ e, BSR R (x' e)) := by
  choose e1 he1 hn1 using fun e => (cpt_nice_bsr (hx e)).1
  choose e2 he2 hn2 using fun e => (cpt_nice_bsr (hx' e)).1
  choose R1 hR1 using fun e => (cpt_nice_bsr (hx e)).2
  choose R2 hR2 using fun e => (cpt_nice_bsr (hx' e)).2
  obtain ⟨ε1, hε1, h1⟩ := Formalism.FourierDecayAlt.P.JCx2.exists_common_eps (fun e ε => JC.NiceCoef Bs ε (x e))
    (fun e ε ε' _ h hF => nice_mono hF h) (fun e => ⟨e1 e, he1 e, hn1 e⟩)
  obtain ⟨ε2, hε2, h2⟩ := Formalism.FourierDecayAlt.P.JCx2.exists_common_eps (fun e ε => JC.NiceCoef Bs ε (x' e))
    (fun e ε ε' _ h hF => nice_mono hF h) (fun e => ⟨e2 e, he2 e, hn2 e⟩)
  let R := (∑ e, |R1 e|) + ∑ e, |R2 e|
  have hb1 : ∀ e, R1 e ≤ R := fun e => (le_abs_self _).trans ((Finset.single_le_sum (f := fun e => |R1 e|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ e)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hb2 : ∀ e, R2 e ≤ R := fun e => (le_abs_self _).trans ((Finset.single_le_sum (f := fun e => |R2 e|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ e)).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  refine ⟨min ε1 ε2, lt_min hε1 hε2, R, fun e => nice_mono (h1 e) (min_le_left _ _),
    fun e g hg hne => (hR1 e g hg hne).trans (hb1 e), fun e => nice_mono (h2 e) (min_le_right _ _),
    fun e g hg hne => (hR2 e g hg hne).trans (hb2 e)⟩
end Formalism.FourierDecayAlt.P.PBF
