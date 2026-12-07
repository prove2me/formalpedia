-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.Tilt.exp_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:50.345898+00:00
-- url     : https://prove2.me/submissions/d0fcd11b-cd45-4b62-8bbf-2b50c0617e77

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Definitions.hex_c8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidue
import Definitions.hex_a1.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerResidueFieldFinitePowerStatement
import Definitions.hex_bc.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSequenceNormBoundsStatement
import Definitions.hex_09.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerCompatibleSequenceApproximationStatement
import Definitions.hex_51.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerFixedPointApproximationStatement
import Definitions.hex_aa.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerDividesFrobeniusDifferenceStatement
import Definitions.hex_8d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerCharacterEqResidueLiftStatement
import Definitions.hex_54.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerResidueCongruenceStatement
import Definitions.hex_3e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFieldEmbeddingsDifferFrobeniusStatement
import Definitions.hex_67.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGaloisExtensionOfEmbeddingStatement
import Definitions.hex_d4.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTeichmullerSequenceCompatibilityStatement
import Definitions.hex_8e.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrobPowRead
import Theorems.hex_71.hex_70.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_oc_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9d.hex_f1.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_galCp_omC
import Theorems.hex_3b.hex_47.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_sh_actT
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_2b.hex_8e.Thm_GlobalTheory_T_exists_galois_extension_of_embedding
import Theorems.hex_11.hex_4d.Thm_GlobalTheory_T_finite_field_embeddings_differ_frobenius
import Theorems.hex_4b.hex_ff.Thm_GlobalTheory_T_teichmuller_residue_congruence
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory.CompanionTheory.LTPer.Tilt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.Tilt
namespace GlobalTheory.CompanionTheory.LTPer.Tilt
theorem _root_.solution {l : ℕ} [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)) (f : ℕ) (hf : 0 < f) (hqf : qOf π = l ^ f)
    (hl : ‖(l : ℂ_[l])‖ ≤ ‖oc K π‖) (h1 : ‖oc K π‖ < 1) (hπ0 : π ≠ 0)
    (hmax : (Ideal.span {π}).IsMaximal) (hfin : Finite (↥(OL K) ⧸ Ideal.span {π}))
    (r₀ : ↥(OL K) →+* Tl l) (hr1 : ∀ c, r₀ c ^ l ^ f = r₀ c) (hr2 : ∀ c, ‖sh (r₀ c) - oc K c‖ ≤ ‖oc K π‖)
    (hrπ : r₀ π = 0) (μ : ↥K.1 →ₐ[ℚ_[l]] Om l) :
    ∃ i : ℕ, ∀ c, ∃ c' : ↥(OL K), sh (r₀ c ^ l ^ i) = omC (μ ((c + π * c' : ↥(OL K)) : ↥K.1)) := by
  obtain ⟨g, hg⟩ := GlobalTheory.T.exists_galois_extension_of_embedding K μ
  haveI := hmax
  haveI := hfin
  letI : Field (↥(OL K) ⧸ Ideal.span {π}) := Ideal.Quotient.field _
  have hker : ∀ a ∈ Ideal.span {π}, r₀ a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hrπ, mul_zero]
  let α : (↥(OL K) ⧸ Ideal.span {π}) →+* Tl l := Ideal.Quotient.lift _ r₀ hker
  obtain ⟨i, hi⟩ := GlobalTheory.T.finite_field_embeddings_differ_frobenius (l := l) (k := ↥(OL K) ⧸ Ideal.span {π}) (D := Tl l) α ((actT g).comp α)
  refine ⟨i, fun c => ?_⟩
  obtain ⟨c', hc'⟩ := GlobalTheory.T.teichmuller_residue_congruence K π f hf hqf hl h1 hπ0 (r₀ c) c (hr1 c) (hr2 c)
  refine ⟨c', ?_⟩
  have h : actT g (r₀ c) = r₀ c ^ l ^ i := hi (Ideal.Quotient.mk _ c)
  rw [← h, sh_actT, hc', oc_eq, galCp_omC, hg]
end GlobalTheory.CompanionTheory.LTPer.Tilt
