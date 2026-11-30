-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.arcBasic_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:38:57.838426+00:00
-- url     : https://prove2.me/submissions/4bcdf612-af7d-4da1-bdca-9601fa1347d8

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
import Theorems.hex_76.hex_7c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_sig_le
import Theorems.hex_f2.hex_17.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_spec
import Theorems.hex_d3.hex_9e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_sum_lenT
import Theorems.hex_15.hex_ed.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_le_three
import Theorems.hex_38.hex_50.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_le_R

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution [NeZero n] [Fintype (K →ₐ[Qp] LL)]
    (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ}
    {up : ZMod n → Bool} {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi) :
    let A := arcOf b w S η up size
    A.OK ∧ (∑ c ∈ A.cuts, A.len c) = n ∧
    (Alt b η up size → ∀ c ∈ A.cuts, A.len c ≤ 3) ∧
    (∀ R : ℕ, 1 ≤ R → One b η R up size → ∀ c ∈ A.cuts, A.len c ≤ R) ∧
    (A.σ PD.p : ℝ) ≤ 3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size := by
  intro A
  obtain ⟨hl, ⟨-, -, hηs, -, -, hthin, -⟩, h20w, -, -, hex⟩ := hB
  have hth : ∀ c ∈ A.cuts, ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c + 1) :=
    fun c hc => (Finset.mem_filter.mp hc).2
  have hlen : ∀ c, A.len c = lenT (Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size) c := fun c => rfl
  have hmemc : ∀ c, ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (c + 1) → c ∈ A.cuts :=
    fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  have hw1 : 1 ≤ w := by
    obtain ⟨i, hi⟩ := hex
    have h1 := hthin i hi
    have h2 := hηs i
    omega
  have hG : w + S ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := by
    unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
    split_ifs <;> omega
  have h1 : 1 ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size := le_trans (by omega) hG
  have hsz : ∀ i, (A.ty i).size = size i := by
    intro i
    show Formalism.MainNotions.LocalTheoryWindows.LT.size
      (if up i then Formalism.MainNotions.LocalTheoryWindows.LT.up (size i) else Formalism.MainNotions.LocalTheoryWindows.LT.down (size i)) = size i
    split <;> rfl
  have hOK : A.OK := by
    unfold Formalism.MainNotions.ArcLiftingSetup.ArcP.OK
    refine ⟨?_, le_rfl, ?_, ?_, ?_, hG, h1, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hex
      exact ⟨i - 1, hmemc _ (by rw [sub_add_cancel]; exact hi)⟩
    · intro c hc
      obtain ⟨hl1, hln, hlf, hlt⟩ := lenT_spec _ c (hth c hc)
      rw [hlen]
      exact ⟨hl1, hln, hmemc _ hlf, fun d hd1 hd2 hmem => hth _ hmem (hlt d hd1 hd2)⟩
    · intro c hc
      rw [hlen]
      exact (lenT_spec _ c (hth c hc)).1
    · intro i
      show Formalism.MainNotions.LocalTheoryWindows.LT.ok η
        (if up i then Formalism.MainNotions.LocalTheoryWindows.LT.up (size i) else Formalism.MainNotions.LocalTheoryWindows.LT.down (size i))
      split <;> exact hηs i
    · intro i _
      rw [hsz]
      show size i + S ≤ Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size
      by_cases hT : Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i
      · have hex' : ∃ i, Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i := ⟨i, hT⟩
        unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
        rw [if_pos hex']
        have := hT.2
        omega
      · have := hthin i hT
        unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.hB
        split_ifs <;> omega
    · right
      refine ⟨rfl, ?_, ?_⟩
      · intro i
        show Formalism.MainNotions.LocalTheoryWindows.LT.thick
          (if up i then Formalism.MainNotions.LocalTheoryWindows.LT.up (size i) else Formalism.MainNotions.LocalTheoryWindows.LT.down (size i)) = true
        split <;> rfl
      · intro c hc
        rw [hsz]
        show size (c + 1) + S ≤ w + S
        have := hthin (c + 1) (hth c hc)
        omega
  refine ⟨hOK, ?_, ?_, ?_, ?_⟩
  · exact sum_lenT (Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size) hex
  · intro hAlt c hc
    rw [hlen]
    exact lenT_le_three _ c (hth c hc) (fun i => (hAlt i).2)
  · intro R _ hOne c hc
    rw [hlen]
    exact lenT_le_R _ c (hth c hc) R hOne.2
  · have hsg := sig_le PD.p hl (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size) w S η h1 hG
    have hσ : A.σ PD.p = ⌈(((2 * (w + S) : ℕ) : ℝ) +
        ((2 * Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size / (PD.p - 1) + 1 : ℕ) : ℝ)) * PD.p /
          ((PD.p : ℝ) - 1) ^ 2 + 1⌉₊ := by
      show ⌈(((2 * (w + S) : ℕ) : ℝ) +
        ((2 * Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size / (PD.p - 1) + 1 : ℕ) : ℝ) / (PD.p : ℝ) ^ (1 - 1)) *
          PD.p / ((PD.p : ℝ) - 1) ^ 2 + 1⌉₊ = _
      rw [Nat.sub_self, pow_zero, div_one]
    rw [hσ]
    exact hsg
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
