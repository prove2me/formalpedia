-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.affOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:22:22.082821+00:00
-- url     : https://prove2.me/submissions/8c076b62-71dc-48b6-87a1-b43c5ceb2e5b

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
import Theorems.hex_61.hex_54.Thm_GlobalTheory_CompanionTheory_AffOmP_kaehler_basis
import Theorems.hex_ce.hex_cf.Thm_GlobalTheory_CompanionTheory_AffOmP_rep_res
import Theorems.hex_f4.hex_24.Thm_GlobalTheory_CompanionTheory_AffOmP_frame_main
import Theorems.hex_a1.hex_44.Thm_GlobalTheory_CompanionTheory_AffOmP_res_bij
import Theorems.hex_0b.hex_ec.Thm_GlobalTheory_CompanionTheory_AffOmP_theta_alg
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_CompanionTheory_AffOmP_exists_lifts
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_6b.hex_ff.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_res
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_86.hex_ad.Thm_GlobalTheory_CompanionTheory_GrForm_FrameEx_dividedPowerFiltration_dividedPowersBot
import Theorems.hex_81.hex_79.Thm_GlobalTheory_CompanionTheory_GrForm_FrameEx_inU_of_SS
import Theorems.hex_2c.hex_ce.Thm_GlobalTheory_CompanionTheory_GrForm_isLift_lft
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_CompanionTheory_GrForm_stFrame
import Theorems.hex_ca.hex_d8.Thm_GlobalTheory_CompanionTheory_GrForm_van
import Theorems.hex_fc.hex_85.Thm_GlobalTheory_CompanionTheory_LocGrStep_loc_gr
import Theorems.hex_61.hex_4f.Thm_GlobalTheory_CompanionTheory_PolyTfCon_polyTf
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_Retract_etale
import Theorems.hex_59.hex_08.Thm_GlobalTheory_Serre_IsTensor_etale
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
open GlobalTheory.CompanionTheory.GrForm
set_option maxHeartbeats 3000000
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution : FormUniq → AffOm := by
  intro hU K _ _ Z q V d ⟨c⟩ a
  have hle : SS q 1 (a + 1) V ≤ inU q V := fun T hT => FrameEx.inU_of_SS T hT
  have hb : TFBase (dividedPowersBot K) 1 (a + 1) :=
    { nil := FrameEx.dividedPowerFiltration_dividedPowersBot K (Nat.succ_ne_zero a)
      tf := fun r x h => by simpa using h
      dv := fun n hn => ⟨0, (n : K)⁻¹, by
        simp only [Nat.cast_one, one_pow]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)⟩ }
  refine ⟨fun j hj => ?_, ?_⟩
  · have hS : Subsingleton (HU (GF q a) (SS q 1 (a + 1) V) j) :=
      van stFrame LocGrStep.loc_gr PolyTfCon.polyTf 1 (a + 1) hb q c a j (Nat.lt_succ_self a) hj
    exact @Function.Injective.subsingleton _ _ _ (res_bij q V a j hle).1 hS
  obtain ⟨E, σ, θ, hGr, hbot, hco, -, hpt⟩ := stFrame 1 (a + 1) hb q c _ (isLift_lft V c.t)
  obtain ⟨Qp, hQ⟩ := PolyTfCon.polyTf (dividedPowersBot K) q (Ideal.Quotient.mk ⊥) 1 (a + 1) {V}
  have hF : IsFil (sP (SS q 1 (a + 1) V)) (sFil (SS q 1 (a + 1) V)) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil _
  have hbot1 : (sFil (SS q 1 (a + 1) V) 1).S E.D = ⊥ := by simpa using hbot 1 one_ne_zero
  obtain ⟨θ', hθ'⟩ := theta_alg q E σ θ hGr hbot1 hpt
  obtain ⟨b, hbb⟩ := kaehler_basis (K := K) (A := Sec q V) c.t c.etale
  obtain ⟨e₀, he₀⟩ := frame_main Qp hF E σ hGr a (fun r' h => (hQ r' (by push_cast at h ⊢; omega)).1) hbot1 θ' c.t
    (by simpa only [hθ'] using hco) b hbb
  let ρ := LinearEquiv.ofBijective ((resU (G q a) hle).pull a) (res_bij q V a a hle)
  refine ⟨(e₀.trans ρ.symm).toLinearMap, fun g₀ g => ?_, (e₀.trans ρ.symm).bijective⟩
  obtain ⟨-, hu⟩ := hU K Z q V
  obtain ⟨c₀, hc₀, -⟩ := hu a g₀ g
  obtain ⟨Λ, hΛ⟩ := exists_lifts q hle E σ θ' (fun T h f => by rw [hθ']; exact hpt T h f)
  have h1 := rep_res hle (thFil (smFun Z q) (a : ℤ)) (thFil (smFun Z q) ((a : ℤ) + 1)) (hc₀ Λ)
  have h2 : e₀ (form K g₀ g) = ρ c₀ := he₀ g₀ g _ (by
    have e : (fun x => Λ.form g₀ g (x ⋙ ObjectProperty.ιOfLE hle)) = liftF E σ θ' g₀ g := funext fun x => hΛ g₀ g x
    rw [← e]
    exact h1)
  have h3 : (e₀.trans ρ.symm) (form K g₀ g) = c₀ := by
    change ρ.symm (e₀ (form K g₀ g)) = c₀
    rw [h2, LinearEquiv.symm_apply_apply]
  change IsForm q V g₀ g ((e₀.trans ρ.symm) (form K g₀ g))
  rw [h3]
  exact hc₀
end GlobalTheory.CompanionTheory.AffOmP
