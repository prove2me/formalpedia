-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgTransport.sub_raise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:40:09.506404+00:00
-- url     : https://prove2.me/submissions/c5698300-dfff-4050-ad8e-ed07efebe0fa

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
import Theorems.hex_68.hex_83.Thm_GlobalTheory_CompanionTheory_RgTransport_prod_plab
import Theorems.hex_22.hex_7e.Thm_GlobalTheory_CompanionTheory_RgTransport_block_raise
import Theorems.hex_89.hex_4f.Thm_GlobalTheory_CompanionTheory_RgTransport_hasChar_tr
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_CompanionTheory_RgTransport_sqMk_surj
import Theorems.hex_89.hex_16.Thm_GlobalTheory_CompanionTheory_RgTransport_sqMk_zero
import Theorems.hex_16.hex_fd.Thm_GlobalTheory_CompanionTheory_RgTransport_sq_E
import Theorems.hex_f9.hex_73.Thm_GlobalTheory_CompanionTheory_RgTransport_sq_Qd
import Theorems.hex_93.hex_da.Thm_GlobalTheory_CompanionTheory_RgTransport_eigen_pow
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_5b.hex_59.Thm_GlobalTheory_CompanionTheory_RgTransport_hasChar_quo
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_CompanionTheory_RgTransport_hasChar_sub
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fc.hex_15.Thm_GlobalTheory_T_quantum_determinant_block_eigenvalue
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgTransport
theorem _root_.solution (hS : StepChar) (hT : TensDecomp) (Y Y' : GMod n) (d : Fin 3 → ℕ) (h : ∑ i, d i = n)
    (S1 S2 : Submodule ℂ (Module.Dual ℂ Y.V)) (T1 T2 : Submodule ℂ (Module.Dual ℂ Y'.V))
    (hS1 : ∀ a b, ∀ φ ∈ S1, (Y.E a b).dualMap φ ∈ S1) (hS2 : ∀ a b, ∀ φ ∈ S2, (Y.E a b).dualMap φ ∈ S2)
    (hT1 : ∀ a b, ∀ φ ∈ T1, (Y'.E a b).dualMap φ ∈ T1) (hT2 : ∀ a b, ∀ φ ∈ T2, (Y'.E a b).dualMap φ ∈ T2)
    (θ : Fin n → Module.Dual ℂ Y.V →ₗ[ℂ] Module.Dual ℂ Y'.V)
    (hθ : ∀ a b p φ, (Y'.E b a).dualMap (θ p φ) = θ p ((Y.E b a).dualMap φ) + if p = b then θ a φ else 0)
    (hθ1 : ∀ p, ∀ φ ∈ S1, θ p φ ∈ T1) (hθ2 : ∀ p, ∀ φ ∈ S2, θ p φ ∈ T2)
    (χ : Fin n → ℂ) (L : Fin n → Fin 3) (hL : ∀ i, (univ.filter fun s => L s = i).card = d i)
    (φ : Module.Dual ℂ Y.V) (hφ : φ ∈ S1)
    (hk : ∀ p q, blk (stdBlocks d h) p < blk (stdBlocks d h) q → (Y.E p q).dualMap φ ∈ S2)
    (hq : ∀ i c, (Qd Y d h i c).dualMap φ - plab χ L i c • φ ∈ S2) (p0 : Fin n) (hne : θ p0 φ ∉ T2)
    (χ'' : Fin n → ℂ) (hchar : HasChar Y' χ'') :
    ∃ ψ ∈ T1, ψ ∉ T2 ∧ (∀ p q, blk (stdBlocks d h) p < blk (stdBlocks d h) q → (Y'.E p q).dualMap ψ ∈ T2) ∧
      ∃ r, (∀ i c, (Qd Y' d h i c).dualMap ψ - plab (χ + Pi.single r 1) L i c • ψ ∈ T2) ∧
        ∀ c, Formalism.QuantumDeterminants.capP (χ + Pi.single r 1) c = Formalism.QuantumDeterminants.capP χ'' c := by
  let mkP := sqMk Y S1 S2 hS1 hS2
  let mkQ' := sqMk Y' T1 T2 hT1 hT2
  let R : Fin n → S1 →ₗ[ℂ] T1 := fun p => (θ p).restrict (hθ1 p)
  have hR : ∀ p, S2.comap S1.subtype ≤ (T2.comap T1.subtype).comap (R p) := fun p x hx => hθ2 p _ hx
  let θq : Fin n → (sqMod Y S1 S2 hS1 hS2).V →ₗ[ℂ] (sqMod Y' T1 T2 hT1 hT2).V :=
    fun p => Submodule.mapQ _ _ (R p) (hR p)
  have hθq0 : ∀ p (x : S1), θq p (mkP x) = mkQ' (R p x) := fun p x => rfl
  have hθq : ∀ a b p x, (sqMod Y' T1 T2 hT1 hT2).E a b (θq p x) =
      θq p ((sqMod Y S1 S2 hS1 hS2).E a b x) + if p = b then θq a x else 0 := by
    intro a b p x
    obtain ⟨x, rfl⟩ := sqMk_surj Y S1 S2 hS1 hS2 x
    change (sqMod Y' T1 T2 hT1 hT2).E a b (θq p (mkP x)) = θq p ((sqMod Y S1 S2 hS1 hS2).E a b (mkP x)) + if p = b then θq a (mkP x) else 0
    rw [hθq0, hθq0]
    change (sqMod Y' T1 T2 hT1 hT2).E a b (sqMk Y' T1 T2 hT1 hT2 (R p x)) = _
    rw [sq_E]
    change _ = θq p (sqMk Y S1 S2 hS1 hS2 ⟨(Y.E b a).dualMap x, hS1 b a _ x.2⟩) + _
    rw [show θq p (sqMk Y S1 S2 hS1 hS2 ⟨(Y.E b a).dualMap x, hS1 b a _ x.2⟩) = mkQ' (R p ⟨(Y.E b a).dualMap x, hS1 b a _ x.2⟩) from rfl]
    by_cases hp : p = b
    · rw [if_pos hp, ← map_add]
      refine congrArg _ (Subtype.ext ?_)
      have := hθ a b p x
      rw [if_pos hp] at this
      exact this
    · rw [if_neg hp, add_zero]
      refine congrArg _ (Subtype.ext ?_)
      have := hθ a b p x
      rw [if_neg hp, add_zero] at this
      exact this
  have hv : mkP ⟨φ, hφ⟩ ∈ leviSub (sqMod Y S1 S2 hS1 hS2) d h χ L := by
    refine ⟨fun a b hab => ?_, fun i c => ?_⟩
    · change (sqMod Y S1 S2 hS1 hS2).E a b (sqMk Y S1 S2 hS1 hS2 ⟨φ, hφ⟩) = 0
      rw [sq_E, sqMk_zero]
      exact hk b a hab
    · obtain ⟨y, hy1, hy2⟩ := sq_Qd Y S1 S2 hS1 hS2 d h i c ⟨φ, hφ⟩
      change Qd _ d h i c (sqMk Y S1 S2 hS1 hS2 ⟨φ, hφ⟩) = plab χ L i c • sqMk Y S1 S2 hS1 hS2 ⟨φ, hφ⟩
      rw [hy2, ← map_smul, ← sub_eq_zero, ← map_sub, sqMk_zero]
      have := hq i c
      rw [← hy1] at this
      exact this
  have hne' : θq p0 (mkP ⟨φ, hφ⟩) ≠ 0 := by
    rw [hθq0]
    intro h0
    exact hne ((sqMk_zero Y' T1 T2 hT1 hT2 _).1 h0)
  obtain ⟨w, hw0, hwk, r, hwq⟩ := block_raise hS hT _ _ d h θq hθq χ L hL _ hv p0 hne'
  obtain ⟨ψ, rfl⟩ := sqMk_surj Y' T1 T2 hT1 hT2 w
  refine ⟨ψ.1, ψ.2, fun h0 => hw0 ((sqMk_zero Y' T1 T2 hT1 hT2 _).2 h0), fun p q hpq => ?_, r, fun i c => ?_, fun c => ?_⟩
  · have := hwk q p hpq
    rw [sq_E, sqMk_zero] at this
    exact this
  · obtain ⟨y, hy1, hy2⟩ := sq_Qd Y' T1 T2 hT1 hT2 d h i c ψ
    have := hwq i c
    rw [hy2, ← map_smul, ← sub_eq_zero, ← map_sub, sqMk_zero] at this
    rw [← hy1]
    exact this
  · have hQ := GlobalTheory.T.quantum_determinant_block_eigenvalue (sqMod Y' T1 T2 hT1 hT2) d h _ hwk (fun i c => plab (χ + Pi.single r 1) L i c) hwq c
    rw [prod_plab] at hQ
    have hc1 := hasChar_sub (trMod Y') T1 (fun a b φ hφ => hT1 b a φ hφ) (hasChar_tr Y' hchar)
    have hc2 : HasChar (sqMod Y' T1 T2 hT1 hT2) χ'' := hasChar_quo _ _ _ hc1
    obtain ⟨k, hkk⟩ := hc2
    have e := eigen_pow _ _ _ (Formalism.QuantumDeterminants.capP χ'' c) hQ k
    rw [hkk c] at e
    by_contra hne2
    have e' := e.symm
    exact hw0 ((smul_eq_zero.1 e').resolve_left (pow_ne_zero k (sub_ne_zero.2 hne2)))
end GlobalTheory.CompanionTheory.RgTransport
