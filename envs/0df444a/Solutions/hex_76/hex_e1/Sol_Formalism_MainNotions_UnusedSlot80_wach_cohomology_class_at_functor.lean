-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.wach_cohomology_class_at_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:47:18.803834+00:00
-- url     : https://prove2.me/submissions/5f270bda-7f97-4fd6-97e8-c1984fa22df6

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Theorems.hex_89.hex_15.Thm_Formalism_MainNotions_UnusedSlot80_wach_cocycle_class_mem_latticeFiniteCohomology
import Theorems.hex_10.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_frobenius_iterate_uniformizer_unit_products
import Theorems.hex_04.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_finrank_of_caseA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (h7 : Formalism.MainNotions.DeltaInvariantLattices.WachCrystallineExtension W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (h2b : Formalism.MainNotions.DeltaInvariantLattices.HerrComplexSecondProperty W)
    (hres : W.gamK = W.gam → ∀ (T : LocLat G Qp LL O) (pr : ↥(W.wachCocyclesDelta T)) (pr' : ↥(W.divisibleCocycles T)),
      (pr' : W.DD T × W.DD T) = (pr : W.DD T × W.DD T) → resH1 T W.GKs (W.clK T pr) = W.cl T pr') :
    Formalism.MainNotions.ArcLiftingSetup.SecondWachFiltration W := by
  intro hC hh M hM T hT _ c y x Λ hΛ _ hΛy hcls
  have hfr := finrank_of_caseA W hC
  obtain ⟨z, hc, hz, rfl⟩ := hcls
  obtain ⟨y', hy', _, hyy⟩ := hΛy
  refine wach_cocycle_class_mem_latticeFiniteCohomology W hC.2.1 hC.2.2 hfr h7 h9 h2b (hres (W.gamK_eq_one hC.2.1 hC.2.2))
    T hT M (by omega) ⟨(y, z), hc⟩ hz Λ ?_ ?_
  · refine (Submonoid.closure_le.mpr ?_) hΛ
    rintro _ ⟨s, rfl⟩
    exact frobenius_iterate_uniformizer_unit_products W hC.2.1 hC.2.2 hfr h9 T hT s
  · show Λ • y ∈ W.N T
    rw [hyy, one_smul]
    exact hy'.1
end Formalism.MainNotions.UnusedSlot80
