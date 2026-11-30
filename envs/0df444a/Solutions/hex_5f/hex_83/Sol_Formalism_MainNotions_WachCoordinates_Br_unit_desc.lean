-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.unit_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:18:41.90049+00:00
-- url     : https://prove2.me/submissions/c65bb3e1-0b1c-423f-9ed4-95c8d3e6d3d1

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
variable [IsDomain O]
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hR : Ring9 W) {w b c : PowerSeries O} (hw : IsUnit w) (hb : Inv1 W b)
    (hc : Inv1 W c) (hc0 : c ≠ 0) (h : b = w * c) :
    ∃ u : (PowerSeries O)ˣ, ιOf hR (u : PowerSeries O) = w := by
  obtain ⟨w', rfl⟩ := hw
  have hwinv : Inv1 W (w' : PowerSeries O) := by
    intro δ hδ
    have e : W.γ₀ δ b = W.γ₀ δ ((w' : PowerSeries O) * c) := by rw [h]
    rw [hb δ hδ, map_mul, hc δ hδ] at e
    rw [h] at e
    exact (mul_right_cancel₀ hc0 e).symm
  have hwinv' : Inv1 W ((w'⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) := by
    intro δ hδ
    have e1 : W.γ₀ δ ((w'⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) * (w' : PowerSeries O) = 1 := by
      rw [← hwinv δ hδ, ← map_mul, Units.inv_mul, map_one]
    calc W.γ₀ δ ((w'⁻¹ : (PowerSeries O)ˣ) : PowerSeries O)
        = W.γ₀ δ ((w'⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) * (w' : PowerSeries O) *
            ((w'⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = ((w'⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) := by rw [e1, one_mul]
  obtain ⟨f, hf⟩ := ιOf_full hR _ hwinv
  obtain ⟨g, hg⟩ := ιOf_full hR _ hwinv'
  have hfg : f * g = 1 := ιOf_inj hR (by rw [map_mul, map_one, hf, hg, Units.mul_inv])
  exact ⟨⟨f, g, hfg, by rw [mul_comm, hfg]⟩, hf⟩
end Formalism.MainNotions.WachCoordinates.Br
