-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:01:00.560454+00:00
-- url     : https://prove2.me/submissions/e8f9f734-1ec7-41d1-add2-d93025b85b88

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_b7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
import Theorems.hex_bb.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_cmon_50792c0939e4
import Theorems.hex_76.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d
import Theorems.hex_04.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
import Theorems.hex_63.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_pow_add_a2d201265ddb
import Theorems.hex_2f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
import Theorems.hex_f4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
namespace IsRep
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {x x' : LocalizedModule T (MRingOver S ι ⧸ idealOver y S)}
    {c : ∀ k, ι k} {s s' : Ω} {a : K → ℤ} (hx : IsRep y S T x c s a) (hx' : IsRep y S T x' c s' a) :
    IsRep y S T (x + x') c (s + s') a := by
  obtain ⟨e1, F1, ⟨d1, hF1, hd1, hv1⟩, h1, rfl⟩ := hx
  obtain ⟨e2, F2, ⟨d2, hF2, hd2, hv2⟩, h2, rfl⟩ := hx'
  have hdeg : e1 + d2 = e2 + d1 := funext fun k => by
    have := hd1 k
    have := hd2 k
    simp only [Pi.add_apply]
    omega
  have hT := cmon_mem_of_mul h1 h2
  refine ⟨e1 + e2, cmon c e2 * F1 + cmon c e1 * F2,
    ⟨e2 + d1, homog_add (homog_mul (homog_cmon c e2) hF1) ?_, fun k => ?_, ?_⟩, hT, ?_⟩
  · rw [← hdeg]
    exact homog_mul (homog_cmon c e1) hF2
  · have := hd1 k
    simp only [Pi.add_apply, Nat.cast_add]
    omega
  · rw [map_add, map_mul, map_mul, aeval_cmon, aeval_cmon, hv1, hv2, prod_pow_add]
    ring
  · rw [LocalizedModule.mk_add_mk]
    have hs : (⟨_, h1⟩ * ⟨_, h2⟩ : T) = ⟨_, hT⟩ :=
      Subtype.ext (by simp only [Submonoid.coe_mul, cmon_add, map_mul])
    rw [hs]
    congr 1
    simp only [Submonoid.smul_def, smul_mk, map_add, map_mul]
end IsRep
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
