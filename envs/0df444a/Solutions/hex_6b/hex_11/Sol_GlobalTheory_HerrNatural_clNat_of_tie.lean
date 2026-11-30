-- Prove2me | solution 1 for GlobalTheory.HerrNatural.clNat_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:43:52.861221+00:00
-- url     : https://prove2.me/submissions/1fca91b7-174e-4036-ba47-3cefb56049f2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HausdorffOfModuleTopologyFiniteDimensional
import Theorems.hex_93.hex_53.Thm_GlobalTheory_HerrNatural_cocycle_eq_zero
import Theorems.hex_c4.hex_b0.Thm_GlobalTheory_HerrNatural_oneTensor_map
import Theorems.hex_8e.hex_8f.Thm_GlobalTheory_HerrNatural_oneTensor_act
import Theorems.hex_96.hex_ac.Thm_GlobalTheory_HerrNatural_one_tmul_inj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrNatural
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace GlobalTheory.HerrNatural
theorem _root_.solution {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW]
    [Algebra O RA] [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)}
    {πA : RA} (E : EtTie W RA RW inclR φR gR πA)
    (hR : Function.Injective (algebraMap O RW))
    (hT2 : ∀ T : LocLat G Qp LL O, T2Space T.V)
    (hsurj : ∀ (T : LocLat G Qp LL O) (x : TW RW T), ∃ b, TWmap φR T b - b = x)
    (γ : ↥W.GKs) (hγ : W.resΓ (γ : G) = W.gam)
    (hdense : Dense {x : ↥W.GKs | ∃ h ∈ {h : ↥W.GKs | W.resΓ (h : G) = 1}, ∃ a : ℕ, x = h * γ ^ a}) :
    W.ClNat := by
  intro T T' f pr pr' hpr
  haveI := hT2 T'
  obtain ⟨b, hb⟩ := hsurj T (E.jD T (pr : W.DD T × W.DD T).1)
  have hb' : TWmap φR T' (oneTensor RW f b) - oneTensor RW f b =
      E.jD T' (pr' : W.DD T' × W.DD T').1 := by
    rw [hpr, E.jD_map, ← oneTensor_map, ← map_sub, hb]
    rfl
  obtain ⟨c, hc, hcv⟩ := E.cl_def T pr b hb
  obtain ⟨c', hc', hcv'⟩ := E.cl_def T' pr' _ hb'
  rw [← hc, ← hc']
  let c₁ : ↥(latticeCocycles (resLat T' W.GKs)) :=
    ⟨(resHom f W.GKs).post c, (resHom f W.GKs).post_Z1T c c.2⟩
  have key : c₁ = c' := by
    have hd := (c₁ - c').2
    have hz := cocycle_eq_zero (T'.ρ.comp W.GKs.subtype) _ hd.1.1 hd.1.2
      {h : ↥W.GKs | W.resΓ (h : G) = 1} γ ?_ ?_ hdense
    · exact sub_eq_zero.1 (Subtype.ext hz)
    · intro g hg
      have h1 := (hcv g ⟨_, c.2.2 g (Set.mem_univ _)⟩ rfl).1 hg
      have h2 := (hcv' g ⟨_, c'.2.2 g (Set.mem_univ _)⟩ rfl).1 hg
      have h3 := congrArg (oneTensor RW f) h1
      rw [map_neg, map_sub, oneTensor_act, ← h2] at h3
      have h4 := one_tmul_inj hR T' _ _ h3
      exact sub_eq_zero.2 (congrArg Subtype.val h4)
    · have h1 := (hcv γ ⟨_, c.2.2 γ (Set.mem_univ _)⟩ rfl).2 hγ
      have h2 := (hcv' γ ⟨_, c'.2.2 γ (Set.mem_univ _)⟩ rfl).2 hγ
      have h3 := congrArg (oneTensor RW f) h1
      have h5 : oneTensor RW f (E.jD T (pr : W.DD T × W.DD T).2) =
          E.jD T' (pr' : W.DD T' × W.DD T').2 := by
        rw [hpr, E.jD_map]
        rfl
      rw [map_sub, map_sub, oneTensor_act, h5, ← h2] at h3
      have h4 := one_tmul_inj hR T' _ _ h3
      exact sub_eq_zero.2 (congrArg Subtype.val h4)
  rw [← key]
  rfl
end GlobalTheory.HerrNatural
