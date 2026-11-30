-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.hats_gI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:37.48836+00:00
-- url     : https://prove2.me/submissions/b671bfd7-2d57-4ecb-ad68-98cd576a424b

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_db.hex_25.Thm_GlobalTheory_HatNF_Den_of_fns
import Theorems.hex_7d.hex_b8.Thm_GlobalTheory_HatNF_Den_fm_comm
import Theorems.hex_ae.hex_a1.Thm_GlobalTheory_HatNF_Den_mG
import Theorems.hex_ef.hex_4e.Thm_GlobalTheory_HatNF_Den_G_gI
import Theorems.hex_43.hex_ec.Thm_GlobalTheory_HatNF_Den_gI_G
import Theorems.hex_f5.hex_ed.Thm_GlobalTheory_HatNF_Den_fn_G
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_ed.hex_74.Thm_Formalism_FourierDecayAlt_P_Fr9_mG
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_9f.hex_78.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_prod
import Theorems.hex_05.hex_65.Thm_Formalism_FourierDecayAlt_P_RuleGD_p_Dr
import Theorems.hex_8b.hex_f3.Thm_Formalism_FourierDecayAlt_P_RuleGD_pb_Drb
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_7a.hex_2e.Thm_Formalism_FourierDecayAlt_P_gaugeConjugation
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution (Y : ℂ) : L.Ahat Y * TL.gI L = TL.gI L * L.Ahat (Y - 1) ∧
    L.R0 Y * TL.gI L = TL.gI L * L.R0 (Y - 1) ∧ L.Ahatv Y * TL.gI L = TL.gI L * L.Ahatv (Y + 1) ∧
    L.R0v Y * TL.gI L = TL.gI L * L.R0v (Y + 1) := by
  have hfn : ∀ x ∈ L.fns, x * L.G = L.G * x := fun x hx => (fm_comm L (of_fns L hx) (mG L)).eq
  have hp : ∀ l, L.p l * L.G = L.G * L.p l + algebraMap ℂ A 1 * L.G := by
    intro l
    have hb : Commute (L.p l) L.Drb := Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.cb (L.p l) (fun i => L.p_cb l i)
    have hg : Commute (L.p l) L.GG := L.p_GG l
    have e1 : SemiconjBy L.Dr (L.p l + 1) (L.p l) := by
      show L.Dr * (L.p l + 1) = L.p l * L.Dr
      rw [mul_add, mul_one, Formalism.FourierDecayAlt.P.RuleGD.p_Dr, one_mul]
    have e : SemiconjBy (L.Dr * L.Drb * L.GG) (L.p l + 1) (L.p l) :=
      (e1.mul_left (hb.symm.add_right (Commute.one_right _))).mul_left
        (hg.symm.add_right (Commute.one_right _))
    rw [map_one, one_mul]
    show L.p l * (L.Dr * L.Drb * L.GG) = L.Dr * L.Drb * L.GG * L.p l + L.Dr * L.Drb * L.GG
    rw [← e.eq, mul_add, mul_one]
  have hpb : ∀ l, L.pb l * L.G = L.G * L.pb l + algebraMap ℂ A 1 * L.G := by
    intro l
    have ha : Commute (L.pb l) L.Dr := Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.c (L.pb l) (fun i => L.pb_c l i)
    have hg : Commute (L.pb l) L.GG := L.pb_GG l
    have e1 : SemiconjBy L.Drb (L.pb l + 1) (L.pb l) := by
      show L.Drb * (L.pb l + 1) = L.pb l * L.Drb
      rw [mul_add, mul_one, Formalism.FourierDecayAlt.P.RuleGD.pb_Drb, one_mul]
    have e : SemiconjBy (L.Dr * L.Drb * L.GG) (L.pb l + 1) (L.pb l) :=
      (SemiconjBy.mul_left ha.symm e1).mul_left (hg.symm.add_right (Commute.one_right _))
    rw [map_one, one_mul]
    show L.pb l * (L.Dr * L.Drb * L.GG) = L.Dr * L.Drb * L.GG * L.pb l + L.Dr * L.Drb * L.GG
    rw [← e.eq, mul_add, mul_one]
  have hnab : L.nab * L.G = L.G * L.nab + algebraMap ℂ A 1 * (L.ζb * L.GGi * L.G) := by
    have h1 : Commute L.nab L.Dr := Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.c L.nab (fun i => L.nab_c i)
    have h2 : Commute L.nab L.Drb := Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.cb L.nab (fun i => L.nab_cb i)
    rw [map_one, one_mul, fn_G L (m_ζb L)]
    show L.nab * (L.Dr * L.Drb * L.GG) = L.Dr * L.Drb * L.GG * L.nab + L.Dr * L.Drb * L.ζb
    simp only [← mul_assoc]
    rw [h1.eq, mul_assoc L.Dr L.nab L.Drb, h2.eq, ← mul_assoc L.Dr L.Drb L.nab,
      mul_assoc (L.Dr * L.Drb) L.nab L.GG, L.nab_GG, mul_add, ← mul_assoc (L.Dr * L.Drb) L.GG L.nab]
  have hnabs : L.nabs * L.G = L.G * L.nabs - algebraMap ℂ A 1 * (L.ζ * L.GGi * L.G) := by
    have h1 : Commute L.nabs L.Dr := Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.c L.nabs (fun i => L.nabs_c i)
    have h2 : Commute L.nabs L.Drb := Formalism.FourierDecayAlt.P.RuleGD.comm_prod L.cb L.nabs (fun i => L.nabs_cb i)
    rw [map_one, one_mul, fn_G L (m_ζ L)]
    show L.nabs * (L.Dr * L.Drb * L.GG) = L.Dr * L.Drb * L.GG * L.nabs - L.Dr * L.Drb * L.ζ
    simp only [← mul_assoc]
    rw [h1.eq, mul_assoc L.Dr L.nabs L.Drb, h2.eq, ← mul_assoc L.Dr L.Drb L.nabs,
      mul_assoc (L.Dr * L.Drb) L.nabs L.GG, L.nabs_GG, mul_sub, ← mul_assoc (L.Dr * L.Drb) L.GG L.nabs]
  have hG := Formalism.FourierDecayAlt.P.gaugeConjugation A r L 1 L.G (TL.gI L) (G_gI L) (gI_G L) hfn hp hpb hnab hnabs
  have key : ∀ X X' : A, TL.gI L * X' * L.G = X → X * TL.gI L = TL.gI L * X' := by
    intro X X' h
    subst h
    rw [mul_assoc (TL.gI L * X') L.G (TL.gI L), G_gI, mul_one]
  have h1 := (hG (Y - 1)).1
  have h2 := (hG (Y - 1)).2.1
  have h3 := (hG (Y + 1)).2.2.1
  have h4 := (hG (Y + 1)).2.2.2
  rw [sub_add_cancel] at h1 h2
  rw [add_sub_cancel_right] at h3 h4
  exact ⟨key _ _ h1, key _ _ h2, key _ _ h3, key _ _ h4⟩
end GlobalTheory.HatNF.Den
