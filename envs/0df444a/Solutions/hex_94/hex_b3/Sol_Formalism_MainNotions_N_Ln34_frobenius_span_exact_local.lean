-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobenius_span_exact_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:34.472345+00:00
-- url     : https://prove2.me/submissions/e51affc6-ec3d-4ae7-b4ee-241437258d6a

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_ca.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_FontExAll
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_45.hex_00.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobeniusSpanDecomposition
import Theorems.hex_d9.hex_f6.Thm_Formalism_MainNotions_N_Ln34_frobenius_span_exact_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_42.hex_65.Thm_Formalism_MainNotions_N_Ln34_mem_LamPS
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS
import Theorems.hex_f4.hex_2d.Thm_Formalism_MainNotions_N_Ln34_mem_PiNS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (W : LocWach PD LL O v n) [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
    {T Tp T'' : LocLat G Qp LL O} (ι : LatHom T.L Tp.L) (π : LatHom Tp.L T''.L)
    (π' Eπ : LetA O n) (h' : ℕ) (c'' : IsCrys PD T''.ρ)
    (hinj : Function.Injective (W.map ι))
    (hex : ∀ x, W.map π x = 0 ↔ ∃ y, W.map ι y = x)
    (h4 : ∀ x : W.DD T, W.map ι x ∈ W.N Tp → x ∈ W.N T)
    (hπ' : IsUnit (algebraMap (LetA O n) W.EE π')) :
    KerLam W ι π π' Eπ h' := by
  have hex' : ∀ x, W.map π x = 0 → ∃ y, W.map ι y = x := fun x hx => (hex x).1 hx
  have hΔ : ∀ x : W.DD T, (∀ δ ∈ W.DelF, W.γD Tp δ (W.map ι x) = W.map ι x) →
      ∀ δ ∈ W.DelF, W.γD T δ x = x := by
    intro x hx δ hδ
    apply hinj
    rw [W.map_γ, hx δ hδ]
  have hL : ∀ (x : W.DD T) (a : LetA O n), a • W.map ι x = W.map ι x → a • x = x := by
    intro x a hx
    apply hinj
    rw [Formalism.MainNotions.LiftingTheory.wmap_map_smul, hx]
  refine ⟨hinj, ?_, fun c => ⟨?_, ?_⟩⟩
  · intro k y hy hyπ
    rw [mem_PiNS] at hy
    obtain ⟨⟨y0, hy0N, rfl⟩, hyΔ⟩ := hy
    have hz : W.map π y0 = 0 := by
      have hu : IsUnit (algebraMap (LetA O n) W.EE (π' ^ k)) := by
        rw [map_pow]
        exact hπ'.pow k
      rw [Formalism.MainNotions.LiftingTheory.wmap_map_smul, ← algebraMap_smul W.EE] at hyπ
      exact (hu.smul_eq_zero).1 hyπ
    obtain ⟨x0, rfl⟩ := hex' y0 hz
    refine ⟨π' ^ k • x0, ?_, Formalism.MainNotions.LiftingTheory.wmap_map_smul W ι _ _⟩
    rw [mem_PiNS]
    refine ⟨⟨x0, h4 x0 hy0N, rfl⟩, hΔ _ ?_⟩
    rw [Formalism.MainNotions.LiftingTheory.wmap_map_smul]
    exact hyΔ
  · intro y hy hyπ
    rw [mem_LamPS] at hy
    obtain ⟨hyE, hyΔ, hyL⟩ := hy
    obtain ⟨x, rfl⟩ := hex' y hyπ
    obtain ⟨z', hz', hz'e⟩ := frobenius_span_exact_lift W ι π c'' hinj hex' h4 (c - 1) (Eπ ^ h' • W.map ι x) hyE
      (by rw [Formalism.MainNotions.LiftingTheory.wmap_map_smul, hyπ, smul_zero])
    refine ⟨x, ?_, rfl⟩
    rw [mem_LamPS]
    refine ⟨?_, hΔ x hyΔ, hL x _ hyL⟩
    have e : z' = Eπ ^ h' • x := hinj (by rw [hz'e, Formalism.MainNotions.LiftingTheory.wmap_map_smul])
    rw [← e]
    exact hz'
  · intro y hy hyπ
    rw [mem_NcS] at hy
    obtain ⟨hyN, hyΔ, hyL⟩ := hy
    obtain ⟨x, rfl⟩ := hex' y hyπ
    refine ⟨x, ?_, rfl⟩
    rw [mem_NcS]
    exact ⟨h4 x hyN, hΔ x hyΔ, hL x _ hyL⟩
end Formalism.MainNotions.N.Ln34
