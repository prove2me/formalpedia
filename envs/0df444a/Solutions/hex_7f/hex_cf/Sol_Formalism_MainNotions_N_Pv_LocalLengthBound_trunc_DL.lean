-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.trunc_DL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:58:36.292073+00:00
-- url     : https://prove2.me/submissions/06b18877-7496-43b5-9b91-32949781d1e1

import Definitions.hex_30.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LengthBoundOfHypotheses
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SemisimpleLetterIffForallMem
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_4b.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSeriesDeltaZero
import Theorems.hex_a6.hex_5d.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_trunc_s___5ef9ae04e97f
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] {c : ZMod n} {M X σ : ℕ} {w z : W.DD T}
    (hz : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T (c - 1) 1 M X σ w z) (hw : Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) w) :
    Formalism.MainNotions.CrystallineLiftingInputs.DL W T c z := by
  obtain ⟨cs, r, s, ⟨-, hcDL, -⟩, hrs, rfl⟩ := hz
  have hφ : ∀ x, Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) x → Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (((W.φD T) ^ 1) x) := by
    intro x hx
    rw [pow_one]
    exact (Formalism.MainNotions.WachCoordinates.Br.φl (W := W) T c ⟨x, hx⟩).2
  have hsub : ∀ x y, Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x → Formalism.MainNotions.CrystallineLiftingInputs.DL W T c y →
      Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (x - y) := by
    intro x y hx hy
    exact (Formalism.MainNotions.WachCoordinates.Br.DDl W T c).sub_mem hx hy
  have hosmul : ∀ (o : O) x, Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x → Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (o • x) := by
    rintro o x ⟨hx1, hx2⟩
    show _ ∧ _
    refine ⟨?_, fun δ hδ => ?_⟩
    · rw [smul_comm, hx1]
    · rw [map_smul, hx2 δ hδ]
  have hasmul : ∀ (a : LetA O n) x, (∀ δ ∈ W.DelF, W.γA δ a = a) →
      Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x → Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (a • x) := by
    rintro a x ha ⟨hx1, hx2⟩
    show _ ∧ _
    refine ⟨?_, fun δ hδ => ?_⟩
    · rw [smul_comm, hx1]
    · rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T δ a x, ha δ hδ, hx2 δ hδ]
  apply hsub
  · exact hosmul _ _ (hφ w hw)
  · exact (Formalism.MainNotions.WachCoordinates.Br.DDl W T c).sum_mem (fun y _ =>
      hasmul _ _ (fun δ hδ => trunc_s_Δ W (hrs y).1 (hrs y).2 δ hδ) (hφ _ (hcDL y).1))
end Formalism.MainNotions.N.Pv.LocalLengthBound
