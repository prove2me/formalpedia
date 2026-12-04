-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvFil_finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:44:32.241923+00:00
-- url     : https://prove2.me/submissions/6bed89b6-b462-46d1-952f-170199b45d11

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Theorems.hex_2a.hex_bf.Thm_Formalism_MainNotions_N_Ln03_Pf_lvFil_finrank_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hfin : FiniteDimensional LL ↥(Dcris PD T.ρ)) (i : ZMod n) (k : ℕ) :
    Module.finrank LL ↥(DcrisL PD T.ρ (W.emb (i + k))) = Module.finrank LL ↥(DcrisL PD T.ρ (W.emb i)) := by
  apply le_antisymm _ (lvFil_finrank_le hfin i k)
  have h := lvFil_finrank_le (W := W) hfin (i + k) (n * k - k)
  have hn : 1 ≤ n := NeZero.one_le
  have e : i + (k : ZMod n) + ((n * k - k : ℕ) : ZMod n) = i := by
    rw [Nat.cast_sub (Nat.le_mul_of_pos_left k hn), Nat.cast_mul, ZMod.natCast_self]
    ring
  rwa [e] at h
end Formalism.MainNotions.N.Ln03.Pf
