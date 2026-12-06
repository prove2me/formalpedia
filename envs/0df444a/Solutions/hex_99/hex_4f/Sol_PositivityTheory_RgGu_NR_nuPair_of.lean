-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.nuPair_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:03:04.134126+00:00
-- url     : https://prove2.me/submissions/fcccd1d3-94b2-49c3-af4c-c02b928d0080

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_a8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquiv
import Definitions.hex_b8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFree
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjectiveStatement
import Definitions.hex_ae.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingTwistedDeterminantSubquotientStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_0f.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_NontrivialOfIsIrreducible
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_CompanionTheory_BZCuspPair_deriv_nontrivial
import Theorems.hex_99.hex_e8.Thm_GlobalTheory_CompanionTheory_BZCuspPair_exists_highest
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_d7.hex_66.Thm_GlobalTheory_CompanionTheory_BZCuspPair_isSmooth_deriv
import Theorems.hex_01.hex_63.Thm_GlobalTheory_CompanionTheory_BZCuspPair_pair_deriv
import Theorems.hex_b5.hex_75.Thm_GlobalTheory_CompanionTheory_BZCuspPair_phi_vanish
import Theorems.hex_ad.hex_3b.Thm_GlobalTheory_CompanionTheory_JacquetCongr_jm_congr_of_equiv
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_CompanionTheory_LSocle_comp_thetaW_thetaW
import Theorems.hex_a9.hex_7c.Thm_GlobalTheory_CompanionTheory_LSocle_equiv_contra_comp_thetaW
import Theorems.hex_53.hex_a5.Thm_GlobalTheory_CompanionTheory_ZcDual_dualCl_nu
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_CompanionTheory_Zcore_dualCl_dualCl
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_LocGL_clTwist_clTwist
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis
import Theorems.hex_0b.hex_88.Thm_GlobalTheory_T_exists_injective_irreducible_subrepresentation
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible
import Theorems.hex_53.hex_29.Thm_GlobalTheory_T_pairing_twisted_determinant_subquotient
import Theorems.hex_12.hex_8c.Thm_PositivityTheory_RgGu_NR_NuP_continuous_inv_addChar
import Theorems.hex_e1.hex_aa.Thm_PositivityTheory_RgGu_NR_NuP_dualCl_fst
import Theorems.hex_a6.hex_5a.Thm_PositivityTheory_RgGu_NR_NuP_nontrivial_of_irr
import Theorems.hex_99.hex_44.Thm_PositivityTheory_RgGu_NR_NuP_nontrivial_of_isIrreducible
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 4000000

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace IrrGL
end IrrGL
end GlobalTheory.LocGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Det
variable {R : Type} [CommRing R]
end Det
end Local
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace IrrGL
end IrrGL
end GlobalTheory.LocGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace IrrGL
end IrrGL
end GlobalTheory.LocGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace IrrGL
end IrrGL
end GlobalTheory.LocGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace IrrGL
end IrrGL
end GlobalTheory.LocGL
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
set_option maxHeartbeats 4000000
open NuP
theorem solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h1 : GlobalTheory.BZSeg.DerivJac k) (h2 : GlobalTheory.BZSeg.JmTheta k) (h3 : DerFin k) : GlobalTheory.BZSeg.NuPair k := by
  intro N V _ _ ω hs hi hng
  have hA := GlobalTheory.CompanionTheory.BZCuspPair.irrAdm
  obtain ⟨ψ, hc, hψ⟩ := exists_continuous_addChar_ne_one k
  have hg : ¬ IsGenericFor ψ ω := fun h => hng ⟨ψ, hc, hψ, h⟩
  have hnt : Nontrivial V := nontrivial_of_isIrreducible hi
  obtain ⟨n, hn0, hnN, hnt2, hlow⟩ := GlobalTheory.CompanionTheory.BZCuspPair.exists_highest ψ hc hψ N ω hs hnt hg
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, N = n + 1 + j + 1 := ⟨N - (n + 1) - 1, by omega⟩
  have hc' := continuous_inv_addChar ψ hc
  have hψ' : ψ⁻¹ ≠ 1 := inv_ne_one.2 hψ
  let B : V →ₗ[ℂ] smoothPart ω.dual →ₗ[ℂ] ℂ := LinearMap.flip (smoothPart ω.dual).subtype
  have hBa : ∀ a b, B a b = (b : Module.Dual ℂ V) a := fun _ _ => rfl
  have hB : ∀ g a b, B (ω g a) (contra ω g b) = B a b := by
    intro g a b
    simp only [hBa, contra_apply]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hnd : ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0 := fun v hv =>
    GlobalTheory.ContraRefl.exists_smooth_form_ne hs (GlobalTheory.SqIntUnit.compactOpen_basis k _) hv
  obtain ⟨B', hB', hn'⟩ := GlobalTheory.CompanionTheory.BZCuspPair.pair_deriv ψ hc hψ n j ω (contra ω) hs (isSmooth_contra _) B hB hnd
    (GlobalTheory.CompanionTheory.BZCuspPair.phi_vanish ψ hc hψ n j ω hs hlow)
  have hD := GlobalTheory.CompanionTheory.BZCuspPair.deriv_nontrivial ψ n j ω hnt2
  have hfl := h3 ψ hc hψ (n + 1) j V ω hs hi
  obtain ⟨S, f, hf⟩ := GlobalTheory.T.exists_injective_irreducible_subrepresentation k (n + 1) _ _ _ _ (GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_deriv ψ j hs) hD
    (IsSubquotient.refl _) hfl
  have := nontrivial_of_irr S
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : S.V)
  have hw1 : f w₀ ≠ 0 := fun h => hw₀ (hf (by rw [h, map_zero]))
  obtain ⟨w', hw'⟩ := hn' (f w₀) hw1
  obtain ⟨Q, hQ, hQcl⟩ := GlobalTheory.T.pairing_twisted_determinant_subquotient k (n + 1) j _ S (GlobalTheory.BZMir.deriv k ψ⁻¹ j (contra ω))
    (GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_deriv ψ⁻¹ j (isSmooth_contra _)) (B'.comp f.toLinearMap)
    (fun g w v => by
      have := hB' g (f w) v
      simpa [f.isIntertwining] using this)
    (fun h0 => hw' (by simpa using LinearMap.congr_fun (LinearMap.congr_fun h0 w₀) w'))
  have hflω : HasFiniteLength ω := hasFiniteLength_of_isIrreducible hi
  obtain ⟨β, hd1, hβ, hj1⟩ := h1 ψ hc hψ n j V ω hs hflω S (IsSubquotient.of_injective f hf)
  have hic : (contra ω).IsIrreducible := GlobalTheory.CompanionTheory.ZcDual.isIrreducible_contra hA ω hs hi
  obtain ⟨β'', hd2, hβ'', hj2⟩ := h1 ψ⁻¹ hc' hψ' n j _ (contra ω) (isSmooth_contra _)
    (hasFiniteLength_of_isIrreducible hic) Q hQ

  have hGK : Zc.Cos.GKLocal k := GlobalTheory.T.local_langlands_of_irreducible_admissible hA
  have hsθ : IsSmooth ((ω.comp (Zc.Cos.thetaW k (n + 1 + j + 1))).comp (Zc.Cos.thetaW k (n + 1 + j + 1))) := by
    rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW]
    exact hs
  have hiθ : Representation.IsIrreducible
      ((ω.comp (Zc.Cos.thetaW k (n + 1 + j + 1))).comp (Zc.Cos.thetaW k (n + 1 + j + 1))) := by
    rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW]
    exact hi
  have E := GlobalTheory.CompanionTheory.LSocle.equiv_contra_comp_thetaW hGK (ω.comp (Zc.Cos.thetaW k (n + 1 + j + 1))) hsθ hiθ
  rw [GlobalTheory.CompanionTheory.LSocle.comp_thetaW_thetaW] at E
  have hj3 : 1 ≤ jm ![(IrrGL.of Q.ρ Q.smooth Q.irr).nu (-(((j : ℂ) + 1) / 2)), β''] hd2
      (ω.comp (Zc.Cos.thetaW k (n + 1 + j + 1))) := by
    rw [GlobalTheory.CompanionTheory.JacquetCongr.jm_congr_of_equiv _ hd2 _ _ E]
    exact hj2
  set α : IrrGL k := (IrrGL.of S.ρ S.smooth S.irr).nu (-(((j : ℂ) + 1) / 2)) with hα
  set Q' : IrrGL k := (IrrGL.of Q.ρ Q.smooth Q.irr).nu (-(((j : ℂ) + 1) / 2)) with hQ'
  have hsum2 : ∀ (x y : IrrGL k), ∑ a, (![x, y] a).1 = x.1 + y.1 := fun x y => by
    simp [Fin.sum_univ_two]
  have hd3 : ∑ i, (![dualCl β'', dualCl Q'] i).1 = n + 1 + j + 1 := by
    rw [hsum2, dualCl_fst, dualCl_fst]
    rw [hsum2] at hd2
    omega
  have hj4 := hj3
  rw [h2 _ V ω hs hflω Q' β'' hd2 hd3] at hj4

  have hcls : dualCl Q' = α.nu 1 := by
    rw [hQ', hQcl, hα, IrrGL.nu_nu, IrrGL.nu_nu, GlobalTheory.CompanionTheory.ZcDual.dualCl_nu hA, GlobalTheory.CompanionTheory.Zcore.dualCl_dualCl hA]
    congr 1
    ring
  have key : ∀ u : IrrGL k, u = α.nu 1 → ∀ hdu : ∑ i, (![dualCl β'', u] i).1 = n + 1 + j + 1,
      1 ≤ jm ![dualCl β'', u] hdu ω → ∃ hd' : ∑ a, (![dualCl β'', α.nu 1] a).1 = n + 1 + j + 1,
        1 ≤ jm ![dualCl β'', α.nu 1] hd' ω := by
    rintro u rfl hdu h
    exact ⟨hdu, h⟩
  obtain ⟨hd', hj5⟩ := key _ hcls hd3 hj4
  have hβ''1 : β''.1 = j + 1 := hβ''
  refine ⟨α, β, dualCl β'', hd1, hd', ?_, ?_, ?_, hj1, hj5⟩
  · show 0 < (IrrGL.of S.ρ S.smooth S.irr).1
    show 0 < n + 1
    omega
  · omega
  · rw [dualCl_fst, hβ''1, hβ]
