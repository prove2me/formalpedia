-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.UnivC.dvO_mem_FilS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:48:54.527898+00:00
-- url     : https://prove2.me/submissions/491667c0-c9eb-4227-aac9-86b31a2a2aef

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Theorems.hex_83.hex_04.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_mem_filCris_of_jumps
import Theorems.hex_d9.hex_f6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__VB_pow_letter_9ce38ce7d204
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_cmpD_letter
import Theorems.hex_86.hex_e0.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_dvO_split
import Theorems.hex_f6.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_alg_5fb34176e3b5
import Theorems.hex_e0.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__Over_over_f4b42b8352b8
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.UnivC
theorem _root_.solution (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (c : ZMod n) (ell s : ℕ)
    (hs : s < ell) {d : ℕ} (b : Fin d → W.DD T)
    (hb : ∀ m, Formalism.MainNotions.LiftingTheory.InNΔi W T (c - (ell : ZMod n)) (b m)) (c₀ : Fin d → O) (u : ℤ)
    (hj : ∀ τ, Formalism.MainNotions.LiftingTheory.Over W τ (c - (s : ZMod n)) → ∀ a, IsJumpV PD T.ρ τ a → u ≤ a) :
    Formalism.MainNotions.ArcLiftingSetup.dvO W T ell b c₀ ∈ Formalism.MainNotions.ArcLiftingSetup.FilS W T c s u := by
  have hlet : c - (ell : ZMod n) + ((ell - s : ℕ) : ZMod n) = c - (s : ZMod n) := by
    rw [Nat.cast_sub hs.le]; ring
  set z := ∑ m, algebraMap O LL (c₀ m) • ((φVB PD (LL := LL) (V := T.V)) ^ (ell - s))
        (Formalism.MainNotions.ArcLiftingSetup.cmpD W T (b m)) with hz
  have hzD : z ∈ DcrisL PD T.ρ (W.emb (c - (s : ZMod n))) := by
    refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
    have := φVB_pow_letter W T _ (ell - s) (cmpD_letter W T _ (hb m))
    rwa [hlet] at this
  have hzF : z ∈ FilCris PD T.ρ u :=
    mem_filCris_of_jumps T.ρ (W.emb (c - (s : ZMod n))) (τOver W hCA.1 (c - (s : ZMod n)))
      (τOver_alg W hCA.1 _) hCA.1.2 u (hj _ (τOver_over W hCA.1 _)) hzD
  rw [dvO_split W T ell s hs.le b c₀]
  exact ⟨z, Submodule.mem_inf.mpr ⟨hzF, hzD⟩, rfl⟩
end Formalism.MainNotions.UnusedSlot80.UnivC
