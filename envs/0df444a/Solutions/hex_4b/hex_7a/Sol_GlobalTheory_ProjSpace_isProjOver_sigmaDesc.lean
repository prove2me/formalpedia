-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_sigmaDesc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:18:15.589654+00:00
-- url     : https://prove2.me/submissions/c6b5d963-182b-4719-a008-3fe14f4ea30a

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_05.hex_79.Thm_P2M_GlobalTheory_ProjSpace_linear__preimage_chart_8ba0b3dcc943
import Theorems.hex_69.hex_16.Thm_P2M_GlobalTheory_ProjSpace_linear__preimage_chart_of_notMem_c88b98e7e353
import Theorems.hex_b9.hex_fb.Thm_P2M_GlobalTheory_ProjSpace_linear__str_46b4411a7448
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_08.hex_86.Thm_GlobalTheory_ProjSpace_isClosedImmersion_sigmaDesc
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.ProjSpace.linearι_str

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
namespace GlobalTheory.ProjSpace
theorem _root_.solution {ι : Type} [Finite ι] {T : ι → Scheme.{0}} (f : ∀ i, T i ⟶ Sp R)
    (h : ∀ i, IsProjOver (f i)) : IsProjOver (Sigma.desc f) := by
  choose n φ hφ e using h
  obtain ⟨M, ⟨a⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i + 1))
  let b : ∀ i, Fin (n i + 1) → Fin (M + 1) := fun i k => (a ⟨i, k⟩).castSucc
  have hb : ∀ i, Function.Injective (b i) := fun i k l hkl =>
    sigma_mk_injective (β := fun i => Fin (n i + 1)) (a.injective (Fin.castSucc_injective _ hkl))
  refine ⟨M, Sigma.desc fun i => φ i ≫ linearι R (hb i),
    isClosedImmersion_sigmaDesc _ (fun i => inferInstance) fun i j hij => ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    obtain ⟨k, hk⟩ := exists_mem_chart R (n i) (φ i x)
    have h1 : (φ i ≫ linearι R (hb i)) x ∈ chart R M (b i k) := (linearι_preimage_chart R (hb i) k).ge hk
    rw [← hy] at h1
    refine (linearι_preimage_chart_of_notMem R (hb j) (k := b i k) ?_).le (x := φ j y) h1
    rintro ⟨l, hl⟩
    exact hij (congrArg Sigma.fst (a.injective (Fin.castSucc_injective _ hl))).symm
  · refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc, Category.assoc, linearι_str, e]
end GlobalTheory.ProjSpace
