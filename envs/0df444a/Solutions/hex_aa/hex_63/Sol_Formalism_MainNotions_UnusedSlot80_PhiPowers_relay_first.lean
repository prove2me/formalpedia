-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.PhiPowers.relay_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:32:04.636535+00:00
-- url     : https://prove2.me/submissions/6c8e1ade-6380-4338-8299-672c91df9272

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Theorems.hex_ef.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_jumpsLet_of_win
import Theorems.hex_7a.hex_48.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_mw_le
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
import Theorems.hex_7f.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_smul_mem_N__d009a2eea2f9
import Theorems.hex_06.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_prodPs_mem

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.PhiPowers
theorem _root_.solution (hs : W.s = 1) (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK) (c : ZMod n) (hc : c ∈ A.cuts) (T : LocLat G Qp LL O)
    (hT : Formalism.MainNotions.ArcLiftingSetup.Win W A T) :
    ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j,
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) (W.π₀ ^ A.M PD.p)
        (Formalism.MainNotions.LiftingTheory.JJ W A.j (2 * A.G₀) (A.M PD.p) • y) ∧
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) 1
        ((∏ s ∈ Finset.range A.j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) • y) := by
  have h5' := h5 T _ _ hT.1 (jumpsLet_of_win W A hA T hT)
  have hM : ∀ k : ℕ, 1 ≤ k → k ≤ A.j →
      Mw A.G₀ A.S A.η (A.ty (c + (k : ZMod n))) ≤ A.G₀ :=
    fun k hk1 hkj => mw_le A hA c hc k hk1 hkj
  have hπ : W.π₀ ∈ W.AΔ := hR.1
  set P := ∏ s ∈ Finset.range A.j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀ with hPdef
  have hPA : P ∈ W.AΔ := prod_mem fun s _ => pow_mem (ps_mem_AΔ W hπ s) _
  have key : ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j, P • y ∈ W.NΔ T ∧
      (letE (c + (A.j : ZMod n)) : LetA O n) • (P • y) = P • y := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, x, hx, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := prodPs_mem W hs hR T h5' c A.G₀ A.j hM x hx
      rw [smul_comm P a]
      refine ⟨smul_mem_NΔ W T ha h1, ?_⟩
      rw [smul_comm (letE (c + (A.j : ZMod n)) : LetA O n) a, h2]
    | zero =>
      exact ⟨by rw [smul_zero]; exact (W.NΔ T).zero_mem, by rw [smul_zero, smul_zero]⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      rw [smul_add, smul_add, h₁.2, h₂.2]
      exact ⟨(W.NΔ T).add_mem h₁.1 h₂.1, rfl⟩
    | neg y _ h =>
      rw [smul_neg, smul_neg, h.2]
      exact ⟨(W.NΔ T).neg_mem h.1, rfl⟩
  intro y hy
  obtain ⟨hN, hl⟩ := key y hy
  refine ⟨⟨P • (P • y), smul_mem_NΔ W T hPA hN, ?_, ?_⟩, ⟨P • y, hN, hl, (one_smul (LetA O n) _).symm⟩⟩
  · rw [smul_comm (letE (c + (A.j : ZMod n)) : LetA O n) P, hl]
  · rw [show Formalism.MainNotions.LiftingTheory.JJ W A.j (2 * A.G₀) (A.M PD.p) = W.π₀ ^ A.M PD.p * (P * P) from ?_,
      mul_smul, mul_smul]
    unfold Formalism.MainNotions.LiftingTheory.JJ
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add, ← two_mul]
    rfl
end Formalism.MainNotions.UnusedSlot80.PhiPowers
