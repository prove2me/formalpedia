-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKTorsion.io_Z1D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:37:21.379437+00:00
-- url     : https://prove2.me/submissions/9c1540c7-2eab-4818-9032-ace4f0443c53

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Definitions.hex_78.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEuler
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_CompanionTheory_BKTorsion_io_mk
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
namespace GlobalTheory.CompanionTheory.BKTorsion
theorem _root_.solution (L : Lattice (O := O) A.ρ) {a : O} (ha : a ≠ 0) (hI : StableSub L (aT L a))
    {c : G → ↥L.T ⧸ aT L a} (hc : c ∈ quotientCocycles L _ hI) : (fun g => io L a (c g)) ∈ divisibleCocycles L := by
  refine ⟨hc.1.comp (io L a), fun g h => ?_⟩
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (c g)
  obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (c h)
  have e : c (g * h) = Submodule.Quotient.mk (s + actT L g t) := by
    rw [hc.2 g h, ← hs, ← ht]; rfl
  show io L a (c (g * h)) = io L a (c g) + actD L g (io L a (c h))
  rw [e, ← hs, ← ht, io_mk L ha, io_mk L ha, io_mk L ha, Submodule.coe_add, smul_add]
  show _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk (A.ρ g (_ • (t : A.V)))
  rw [map_smul]
  rfl
end GlobalTheory.CompanionTheory.BKTorsion
