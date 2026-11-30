-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ker_locPart_bdba251537d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:59:43.597878+00:00
-- url     : https://prove2.me/submissions/f23a0c70-53d8-4efb-b070-5bf03c92c17f

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_97.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_isMultiHomog_iff_996ad94a68cb
import Theorems.hex_3a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_comp_mem_bc4e9af58b8e
import Theorems.hex_42.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc
import Theorems.hex_69.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_map_monomial_one_1b44b87f2f87
import Theorems.hex_c0.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mk_mem_locPart_df53c0e0f35b
import Theorems.hex_15.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_congr_d5bce3c2f1d6
import Theorems.hex_3d.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_locPart_normal_08758cc7f277
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_40.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mk_005246ee0b4a
import Theorems.hex_79.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_monomial_c924bda32e49
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_2f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_smul_mk_f8b5b4651af7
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
variable (y)
variable (p)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution [Fact p.Prime] (hP : IsMultiHomogIdeal (mCoordIdeal y)) (I : ∀ k, Finset (ι k)) (a : K → ℤ)
    {x : LocalizedModule (KH.cellMon ℤ I) (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a)
    (h0 : redLoc y p I x = 0) :
    ∃ x' ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a, x = (p : ℤ) • x' := by
  obtain ⟨F, t, e, ht, hte, hF, rfl⟩ := locPart_normal y hx
  rcases hF with rfl | ⟨hc, hF⟩
  · exact ⟨0, zero_mem _, by simp⟩
  rw [redLoc_mk, redRing_mk] at h0
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (h0.trans (LocalizedModule.zero_mk 1).symm)
  simp only [one_smul, smul_zero, Submonoid.smul_def, GenOnFibres.smul_mk] at hu
  rw [Ideal.Quotient.eq_zero_iff_mem] at hu
  obtain ⟨d, hud, hd⟩ := cellMon_lift u.2
  rw [hud, ← map_monomial_one p d, ← map_mul] at hu
  have hsurj : Function.Surjective
      (MvPolynomial.map (Int.castRingHom (ZMod p)) : MRingOver ℤ ι →+* MRingOver (ZMod p) ι) :=
    MvPolynomial.map_surjective _ ZMod.intCast_surjective
  have hmem : monomial d 1 * F ∈
      mCoordIdeal y ⊔ Ideal.comap (MvPolynomial.map (Int.castRingHom (ZMod p)) : MRingOver ℤ ι →+* _) ⊥ := by
    rw [← Ideal.comap_map_of_surjective _ hsurj]
    exact hu
  obtain ⟨q, hq, g0, hg0, hsum⟩ := Submodule.mem_sup.mp hmem
  have hg0' : g0 ∈ Ideal.span {C ((p : ℤ))} := by
    have h1 : g0 ∈ RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p)) : MRingOver ℤ ι →+* _) := by
      rw [RingHom.mem_ker]
      exact Ideal.mem_bot.mp (Ideal.mem_comap.mp hg0)
    rwa [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton] at h1
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hg0'
  have hU : IsMultiHomog (monomial d 1 : MRingOver ℤ ι) fun k => ∑ i, d ⟨k, i⟩ := by
    classical
    exact GenOnFibres.homog_monomial d 1 _ fun k => rfl
  have hUF := GenOnFibres.homog_mul hU hF
  set D : K → ℕ := (fun k => ∑ i, d ⟨k, i⟩) + fun k => ((a + fun k => (e k : ℤ)) k).toNat with hDdef
  have hcomp := congrArg (weightedHomogeneousComponent blockWt D) hsum
  rw [map_add, mul_comm g, weightedHomogeneousComponent_C_mul,
    weightedHomogeneousComponent_eq_self ((isMultiHomog_iff _ _).mp hUF)] at hcomp
  have hq' := comp_mem hP hq D
  set g' := weightedHomogeneousComponent blockWt D g
  have hg' : IsMultiHomog g' D := (isMultiHomog_iff _ _).mpr (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hD : D = fun k => ((a + fun k => (((fun k => ∑ i, d ⟨k, i⟩) + e) k : ℤ)) k).toNat := by
    funext k
    have := hc k
    simp only [hDdef, Pi.add_apply, Nat.cast_add] at this ⊢
    omega
  refine ⟨LocalizedModule.mk (Ideal.Quotient.mk _ g') ⟨_, mul_mem hd ht⟩,
    mk_mem_locPart (GenOnFibres.homog_mul hU hte) (Submodule.subset_span ⟨g', ⟨fun k => ?_, hD ▸ hg'⟩, rfl⟩), ?_⟩
  · have := hc k
    simp only [Pi.add_apply, Nat.cast_add] at this ⊢
    omega
  rw [← LocalizedModule.mk_cancel_common_left ⟨monomial d 1, hd⟩ ⟨t, ht⟩ (Ideal.Quotient.mk _ F),
    Submonoid.smul_def, GenOnFibres.smul_mk, ← Int.cast_smul_eq_zsmul (MRingOver ℤ ι), LocalizedModule.smul'_mk,
    GenOnFibres.smul_mk]
  congr 1
  rw [Ideal.Quotient.eq, idealOver_int]
  show monomial d 1 * F - ((p : ℤ) : MRingOver ℤ ι) * g' ∈ mCoordIdeal y
  rw [← hcomp, ← eq_intCast (C : ℤ →+* MRingOver ℤ ι) (p : ℤ)]
  convert hq' using 1
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
