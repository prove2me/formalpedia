-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_right_ee64f0a89e58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:13.146384+00:00
-- url     : https://prove2.me/submissions/390ca97b-950e-4f51-966a-13f4b90154aa

import Mathlib
import Definitions.hex_86.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechMapDeg
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Theorems.hex_a6.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_finite_of_ker_le_862046948fe4
import Theorems.hex_4e.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_hMap_mk_a50f74b12a45
import Theorems.hex_b1.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_cechMap_comp_eq_zero_13a4340ef3f2
import Theorems.hex_52.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_lift_cocycle_01598203e9af
import Theorems.hex_5b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechSES_adjust_418af244cff0
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_95.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechMapDeg_full_9d784ee30066
import Theorems.hex_3c.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechTop_full_a79b334ef4b9
import Theorems.hex_57.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechD_cechMap_6ce5ab914b62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {M' M M'' : Type} [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
  [IsScalarTower S (MRingOver S ι) M'] [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
  [IsScalarTower S (MRingOver S ι) M] [AddCommGroup M''] [Module (MRingOver S ι) M''] [Module S M'']
  [IsScalarTower S (MRingOver S ι) M'']
  {𝓜' : (K → ℤ) → Submodule S M'} {𝓜 : (K → ℤ) → Submodule S M} {𝓜'' : (K → ℤ) → Submodule S M''}
  {g : M' →ₗ[MRingOver S ι] M} {h : M →ₗ[MRingOver S ι] M''}
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
theorem _root_.solution (hSq : KH.CechDSqStatement) (hDeg : KH.CechDDegStatement)
    (h𝓜' : KH.IsMGraded S ι 𝓜') (h𝓜 : KH.IsMGraded S ι 𝓜) (h𝓜'' : KH.IsMGraded S ι 𝓜'')
    (hg : KH.IsMGradedMap S ι 𝓜' 𝓜 g) (hh : KH.IsMGradedMap S ι 𝓜 𝓜'' h) (hinj : Function.Injective g)
    (hsurj : Function.Surjective h) (hex : LinearMap.range g = LinearMap.ker h) (hS : IsNoetherianRing S)
    (c : K → ℤ) (n : ℕ) (hF : Module.Finite S (KH.cechHc ι 𝓜 c n))
    (hF' : Module.Finite S (KH.cechHc ι 𝓜' c (n + 1))) : Module.Finite S (KH.cechHc ι 𝓜'' c n) := by
  have hπ : ∀ p : pairs g 𝓜 𝓜' c n, KH.cechMap S ι h n p.1.1 ∈ KH.cechZc ι 𝓜'' c n := fun p =>
    ⟨(KHCechMapDeg.full S K ι M M'' 𝓜 𝓜'' h c n hh).1 _ p.2.1, LinearMap.mem_ker.mpr (by
      rw [KHTheoremS.cechD_cechMap, p.2.2.2, cechMap_comp_eq_zero hex])⟩
  refine finite_of_ker_le
    (Submodule.mkQ ((KH.cechBc ι 𝓜'' c n).comap (KH.cechZc ι 𝓜'' c n).subtype) ∘ₗ
      LinearMap.codRestrict (KH.cechZc ι 𝓜'' c n)
        (((KH.cechMap S ι h n).restrictScalars S) ∘ₗ LinearMap.fst S _ _ ∘ₗ (pairs g 𝓜 𝓜' c n).subtype) hπ)
    ?_
    (Submodule.mkQ ((KH.cechBc ι 𝓜' c (n + 1)).comap (KH.cechZc ι 𝓜' c (n + 1)).subtype) ∘ₗ
      LinearMap.codRestrict (KH.cechZc ι 𝓜' c (n + 1))
        (LinearMap.snd S _ _ ∘ₗ (pairs g 𝓜 𝓜' c n).subtype) (fun p => p.2.2.1))
    (LinearMap.range (hMap h hh c n)) ?_ ?_
  · intro x
    obtain ⟨z'', rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy, w, hw, hyw, hyz⟩ := lift_cocycle hSq hDeg h𝓜' h𝓜 h𝓜'' hg hh hinj hsurj hex z''.2
    refine ⟨⟨(y, w), hy, hw, hyw⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply]
    congr 1
    exact Subtype.ext hyz
  · rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  · intro p hp
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    obtain ⟨v, hv, hvw⟩ := (hp : p.1.2 ∈ KH.cechBc ι 𝓜' c (n + 1))
    obtain ⟨hz, he⟩ := adjust hg hex p.2.1 p.2.2.2 hv hvw
    refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
    rw [hMap_mk, LinearMap.comp_apply, Submodule.mkQ_apply]
    congr 1
    exact Subtype.ext he
end GroundTheory.Heights₂.Heights.Kleiman.KHCechSES
