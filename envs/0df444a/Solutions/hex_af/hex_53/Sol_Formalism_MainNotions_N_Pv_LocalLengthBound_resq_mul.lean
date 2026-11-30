-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.resq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:04.528651+00:00
-- url     : https://prove2.me/submissions/6337d0ca-b024-4c64-a80d-84c6c2301439

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Theorems.hex_93.hex_59.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_resq_spec
import Theorems.hex_0f.hex_82.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_resq_eq
import Theorems.hex_39.hex_bd.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A___8a6a4f4c28a9
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
  (hAq : ∀ (i : ZMod n) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    ∃ (o : O) (g' : LetA O n), g' ∈ W.AΔ ∧
      g = algebraMap O (LetA O n) o * letE i + Formalism.MainNotions.LiftingTheory.qp W * g')
  (hqc : ∀ (i : ZMod n) (o : O) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    algebraMap O (LetA O n) o * letE i = Formalism.MainNotions.LiftingTheory.qp W * g → o = 0)
include hqc
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (i : ZMod n) {g h : LetA O n} (hg : g ∈ W.AΔ)
    (hh : h ∈ W.AΔ) : resq W hAq i (g * h) = resq W hAq i g * resq W hAq i h := by
  obtain ⟨g₁, hg₁, e₁⟩ := resq_spec W hAq i hg
  obtain ⟨h₁, hh₁, e₂⟩ := resq_spec W hAq i hh
  have hE : (letE i : LetA O n) * letE i = letE i := letE_idem i
  have hq := qp_mem_AΔ' W hR
  have he := letE_mem_AΔ W i
  have ha := W.AΔ.algebraMap_mem (resq W hAq i g)
  have hb := W.AΔ.algebraMap_mem (resq W hAq i h)
  refine resq_eq W hAq hqc i (W.AΔ.mul_mem hg hh)
    (g' := algebraMap O (LetA O n) (resq W hAq i g) * letE i * h₁
      + g₁ * (algebraMap O (LetA O n) (resq W hAq i h) * letE i) + Formalism.MainNotions.LiftingTheory.qp W * g₁ * h₁)
    (W.AΔ.add_mem (W.AΔ.add_mem (W.AΔ.mul_mem (W.AΔ.mul_mem ha he) hh₁)
      (W.AΔ.mul_mem hg₁ (W.AΔ.mul_mem hb he))) (W.AΔ.mul_mem (W.AΔ.mul_mem hq hg₁) hh₁)) ?_
  have h2 : (letE i : LetA O n) * (g * h) = ((letE i : LetA O n) * g) * ((letE i : LetA O n) * h) := by
    linear_combination (-(g * h)) * hE
  rw [h2, e₁, e₂, map_mul]
  linear_combination (algebraMap O (LetA O n) (resq W hAq i g) *
    algebraMap O (LetA O n) (resq W hAq i h)) * hE
end Formalism.MainNotions.N.Pv.LocalLengthBound
