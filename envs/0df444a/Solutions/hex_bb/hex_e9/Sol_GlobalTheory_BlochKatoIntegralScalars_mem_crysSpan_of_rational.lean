-- Prove2me | solution 1 for GlobalTheory.BlochKatoIntegralScalars.mem_crysSpan_of_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:18:08.246987+00:00
-- url     : https://prove2.me/submissions/3b59d731-ec47-4d57-a7d5-1b1cea5b0c1a

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_BlochKatoIntegralScalars_compactSpace_GK
import Theorems.hex_1b.hex_87.Thm_GlobalTheory_BlochKatoIntegralScalars_exists_pow_mul_mem_OL
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_BlochKatoIntegralScalars_toLL_injective
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O₀ : Type} [CommRing O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  (Bw : LocBridge l E Ω Gw O₀) (P : LocPrime l) {m : ℕ}
namespace GlobalTheory.BlochKatoIntegralScalars
theorem _root_.solution {O' : Type} [CommRing O'] [IsDomain O'] (ι : O₀ →+* O')
    (hι : Function.Injective ι) (T : (Ω ≃ₐ[E] Ω) →* GL (Fin m) O₀)
    (c : ↥(Loc.GK Bw.Kw) → Fin m → ↥Bw.LL.1)
    (hc : c ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (P.PD Bw.Kw) (Bw.rep (T.comp Gw.subtype)))
    (y : ↥Gw → Fin m → FractionRing O')
    (hy : ∀ g a, ∃ n d : O₀, (d ≠ 0 ∧ Bw.toLL d * c (Bw.e g) a = Bw.toLL n) ∧
      algebraMap O' (FractionRing O') (ι d) * y g a = algebraMap O' (FractionRing O') (ι n))
    (z : ↥Gw → Fin m → KmodO O') (hz : ∀ g a, z g a = Submodule.Quotient.mk (y g a)) :
    z ∈ crysSpan Bw P ι T := by
  haveI := compactSpace_GK Bw.Kw
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_OL Bw.LL c hc.1.1
  let f : ↥Gw → Fin m → O₀ := fun g j => Bw.eO.symm ⟨_, hN (Bw.e g) j⟩
  have hf : ∀ g j, Bw.toLL (f g j) = (l : Bw.LL.1) ^ N * c (Bw.e g) j := by
    intro g j
    show ((Bw.eO (Bw.eO.symm _) : Loc.OL Bw.LL) : Bw.LL.1) = _
    rw [RingEquiv.apply_symm_apply]
  have hφ : Function.Injective ((algebraMap O' (FractionRing O')).comp ι) :=
    (IsFractionRing.injective O' (FractionRing O')).comp hι
  have hl0 : (l : O₀) ≠ 0 := by
    intro h
    have := congrArg Bw.toLL h
    rw [map_natCast, map_zero] at this
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast this)
  have hl1 : (l : FractionRing O') ≠ 0 := by
    intro h
    apply hl0
    apply hφ
    rw [map_natCast, map_zero, h]
  refine Submodule.subset_span ⟨((l : FractionRing O') ^ N)⁻¹, f, ?_, fun g j => ?_⟩
  · have := (Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (P.PD Bw.Kw) (Bw.rep (T.comp Gw.subtype))).smul_mem ((l : Bw.LL.1) ^ N) hc
    unfold IsCrysCocycle
    convert this using 1
    funext g j
    rw [hf, MulEquiv.apply_symm_apply]
    rfl
  · rw [hz]
    congr 1
    obtain ⟨n, d, ⟨hd, h1⟩, h2⟩ := hy g j
    have h3 : d * f g j = (l : O₀) ^ N * n := by
      apply toLL_injective Bw
      rw [map_mul, map_mul, hf, map_pow, map_natCast, ← h1]
      ring
    have h4 := congrArg ((algebraMap O' (FractionRing O')).comp ι) h3
    rw [map_mul, map_mul, map_pow, map_natCast] at h4
    simp only [RingHom.comp_apply] at h4
    have hd' : algebraMap O' (FractionRing O') (ι d) ≠ 0 := fun h =>
      hd (hφ (by rw [map_zero]; exact h))
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hl1)]
    apply mul_left_cancel₀ hd'
    rw [h4, ← h2]
    ring
end GlobalTheory.BlochKatoIntegralScalars
