-- Prove2me | solution 1 for GlobalTheory.NL.Isog.isog_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:58:31.21383+00:00
-- url     : https://prove2.me/submissions/cef4d294-47cc-4a32-9140-5a18dfc9e958

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_90.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIntegralBis
import Definitions.hex_73.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SaturatedAndIsogenyInvariant
import Theorems.hex_36.hex_53.Thm_GlobalTheory_NL_Isog_pow_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.Isog
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace GlobalTheory.NL.Isog
theorem _root_.solution {T' T : LocLat G Qp LL O} (f : LatHom T'.L T.L)
    (hi : Function.Bijective f.f → Function.Injective (W.map f) ∧
      (∃ c : ℕ, ∀ y : W.DD T, ∃ x : W.DD T', W.map f x = ((PD.p : O) ^ c) • y ∧
        (y ∈ W.N T → x ∈ W.N T')) ∧
      ∀ x : W.DD T', W.map f x ∈ W.N T ↔ x ∈ W.N T') : p6V W f := by
  intro hf
  obtain ⟨hinj, ⟨c, hc⟩, -⟩ := hi hf
  refine ⟨fun x _ hx => hinj (hx.trans (map_zero _).symm), fun y hy => ?_⟩
  obtain ⟨x, hx, hxN⟩ := hc y
  exact ⟨c, x, hxN hy, hx.trans (pow_smul_eq W T c y).symm⟩
end GlobalTheory.NL.Isog
