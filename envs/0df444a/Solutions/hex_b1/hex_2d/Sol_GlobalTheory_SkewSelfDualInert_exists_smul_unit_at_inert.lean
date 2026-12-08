-- Prove2me | solution 1 for GlobalTheory.SkewSelfDualInert.exists_smul_unit_at_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:54:46.901223+00:00
-- url     : https://prove2.me/submissions/9519ae9e-a8c6-42f3-b60a-ca998a751ade

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_SkewSelfDualInert_exists_local_generator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_Frames_exists_local_generator
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_IdealIdele_exists_local_generator
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_51.hex_2c.Thm_GlobalTheory_PicAffineSpace_exists_local_generator
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors
namespace GlobalTheory.SkewSelfDualInert
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)),
    Ideal.map (algebraMap (𝓞 F) (𝓞 E)) v.asIdeal = w.asIdeal → ∀ δ₁ : 𝓞 E, δ₁ ≠ 0 →
    ∃ f : F, f ≠ 0 ∧ ∃ u : 𝓞 E, (u : E) = algebraMap F E f * (δ₁ : E) ∧ u ∉ w.asIdeal := by
  intro F E _ _ _ _ _ v w hw δ₁ hδ₁
  classical
  obtain ⟨π, hπv, hπ0, s, hs, hsπ⟩ := exists_local_generator (𝓞 F) v.asIdeal v.asIdeal v.ne_bot v.isPrime.ne_top
  set P := w.asIdeal
  have hex : ∃ i, δ₁ ∉ P ^ i := by
    by_contra h
    push_neg at h
    have : δ₁ ∈ ⨅ i, P ^ i := Submodule.mem_iInf _ |>.2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P w.isPrime.ne_top] at this
    exact hδ₁ this
  let i := Nat.find hex
  have hi : δ₁ ∉ P ^ i := Nat.find_spec hex
  have hi0 : i ≠ 0 := fun h => hi (by rw [h, pow_zero, Ideal.one_eq_top]; trivial)
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero hi0
  have hδj : δ₁ ∈ P ^ j := by
    by_contra h; exact Nat.find_min hex (by omega : j < i) h

  have hle1 : Ideal.span {s} * v.asIdeal ≤ Ideal.span {π} := Ideal.mul_le.2 fun a ha b hb => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hsπ b hb)
  have hle2 : Ideal.span {s ^ j} * v.asIdeal ^ j ≤ Ideal.span {π ^ j} := by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← mul_pow]
    exact Ideal.pow_right_mono hle1 j
  have hle3 := Ideal.map_mono (f := algebraMap (𝓞 F) (𝓞 E)) hle2
  rw [Ideal.map_mul, Ideal.map_pow, hw, Ideal.map_span, Ideal.map_span, Set.image_singleton,
    Set.image_singleton] at hle3
  have hmem := hle3 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hδj)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  have hco : ∀ a : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 E) a : 𝓞 E) : E) = algebraMap F E (a : F) := fun a => by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F E]; rfl
  have hπF : (π : F) ≠ 0 := by exact_mod_cast hπ0
  refine ⟨(s : F) ^ j / (π : F) ^ j, ?_, t, ?_, ?_⟩
  · have hsF : (s : F) ≠ 0 := by
      intro h0
      have : s = 0 := by exact_mod_cast h0
      exact hs (this ▸ zero_mem _)
    exact div_ne_zero (pow_ne_zero _ hsF) (pow_ne_zero _ hπF)
  · have e1 : (t : E) * algebraMap F E ((π : F) ^ j) = algebraMap F E ((s : F) ^ j) * (δ₁ : E) := by
      have h2 := congrArg (algebraMap (𝓞 E) E) ht
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow] at h2
      have h3 : ∀ a : 𝓞 F, algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) a) = algebraMap F E (a : F) := hco
      rw [h3, h3] at h2
      rw [map_pow, map_pow]
      exact h2
    have hπE : algebraMap F E ((π : F) ^ j) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ hπF)
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hπE, e1]
  · intro htP
    have hπP : algebraMap (𝓞 F) (𝓞 E) π ∈ P := hw ▸ Ideal.mem_map_of_mem _ hπv
    have h1 : algebraMap (𝓞 F) (𝓞 E) (s ^ j) * δ₁ ∈ P ^ (j + 1) := by
      rw [← ht, pow_succ', map_pow]
      exact Ideal.mul_mem_mul htP (Ideal.pow_mem_pow hπP j)
    have hsP : algebraMap (𝓞 F) (𝓞 E) s ∉ P := by
      intro h
      have hc : Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) P = v.asIdeal :=
        ((v.isMaximal.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top)
          (by show v.asIdeal ≤ Ideal.comap _ P; rw [← hw]; exact Ideal.le_comap_map))).symm
      exact hs (hc ▸ Ideal.mem_comap.2 h)
    have hcop : IsCoprime (P ^ (j + 1)) (Ideal.span {algebraMap (𝓞 F) (𝓞 E) (s ^ j)}) := by
      rw [map_pow, ← Ideal.span_singleton_pow]
      refine IsCoprime.pow ?_
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have := w.isMaximal.eq_of_le hne le_sup_left
      apply hsP
      show _ ∈ w.asIdeal
      rw [this]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hdvd : P ^ (j + 1) ∣ Ideal.span {algebraMap (𝓞 F) (𝓞 E) (s ^ j)} * Ideal.span {δ₁} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact h1
    have := hcop.dvd_of_dvd_mul_left hdvd
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at this
    exact hi (hj ▸ this)
end GlobalTheory.SkewSelfDualInert
