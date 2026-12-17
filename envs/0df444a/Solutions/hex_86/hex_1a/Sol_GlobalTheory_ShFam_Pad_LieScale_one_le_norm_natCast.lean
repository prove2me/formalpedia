-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.LieScale.one_le_norm_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:33.345101+00:00
-- url     : https://prove2.me/submissions/458bb995-d1e2-4a77-8c6f-d985ed129001

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_b7.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeB
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
import Theorems.hex_42.hex_d5.Thm_P2M_GlobalTheory_ShFam_Pad_LieScale_norm_intCast_le_one__8ba1eafecbe8
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieScale
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
namespace GlobalTheory.ShFam.Pad.LieScale
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hpC : ‖(p : C)‖ = (p : ℝ)⁻¹) {b : ℕ} (hb : ¬ p ∣ b) :
    1 ≤ ‖(b : C)‖ := by
  have hcop : Nat.Coprime b p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hb).symm
  have e : (b : ℤ) * Nat.gcdA b p + (p : ℤ) * Nat.gcdB b p = 1 := by
    have := Nat.gcd_eq_gcd_ab b p
    rw [hcop.gcd_eq_one] at this
    exact_mod_cast this.symm
  have e' : (b : C) * (Nat.gcdA b p : C) + (p : C) * (Nat.gcdB b p : C) = 1 := by
    have := congrArg (Int.cast : ℤ → C) e
    push_cast at this
    exact this
  have h1 : (1 : ℝ) ≤ max ‖(b : C)‖ (p : ℝ)⁻¹ := by
    calc (1 : ℝ) = ‖(1 : C)‖ := norm_one.symm
      _ = ‖(b : C) * (Nat.gcdA b p : C) + (p : C) * (Nat.gcdB b p : C)‖ := by rw [e']
      _ ≤ max ‖(b : C) * (Nat.gcdA b p : C)‖ ‖(p : C) * (Nat.gcdB b p : C)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max ‖(b : C)‖ (p : ℝ)⁻¹ := by
        rw [norm_mul, norm_mul, hpC]
        exact max_le_max (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one' _))
          (mul_le_of_le_one_right (by positivity) (norm_intCast_le_one' _))
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rcases le_max_iff.1 h1 with h | h
  · exact h
  · linarith
end GlobalTheory.ShFam.Pad.LieScale
