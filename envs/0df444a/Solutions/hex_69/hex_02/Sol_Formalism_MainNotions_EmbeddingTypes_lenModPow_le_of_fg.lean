-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.lenModPow_le_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:42:01.271225+00:00
-- url     : https://prove2.me/submissions/d7989a4d-9ade-4c48-ad9b-2e27477242aa

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_4b.hex_4f.Thm_Formalism_RepresentationBoundsCohomology_rowColength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
variable {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (L : Lattice (O := O) ρ) [Module.Finite O (H1fQuotient PD L)] (n : ℕ) :
    lenModPow PD L n ≤ (n : ℕ∞) * (finrank O (H1fQuotient PD L) : ℕ∞) * lenOl PD (O := O) +
      Module.length O (Submodule.torsion O (H1fQuotient PD L)) := by
  let I : Submodule O (H1fQuotient PD L) :=
    LinearMap.range ((((PD.p : ℕ) : O) ^ n) • (LinearMap.id : H1fQuotient PD L →ₗ[O] H1fQuotient PD L))
  have h1 := Formalism.RepresentationBoundsCohomology.rowColength O (H1fQuotient PD L) I PD.p n (fun m => ⟨m, rfl⟩)
  have hle : (latticeCoboundaries L).comap (latticeFiniteCocycles PD L).subtype ≤ (powB PD L n).comap (latticeFiniteCocycles PD L).subtype :=
    Submodule.comap_mono le_sup_right
  have hI : I ≤ LinearMap.ker (Submodule.factor hle) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker]
    change Submodule.factor hle ((((PD.p : ℕ) : O) ^ n) • Submodule.Quotient.mk c) = 0
    rw [← Submodule.Quotient.mk_smul]
    change (Submodule.Quotient.mk ((((PD.p : ℕ) : O) ^ n) • c) :
      ↥(latticeFiniteCocycles PD L) ⧸ (powB PD L n).comap (latticeFiniteCocycles PD L).subtype) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left ⟨c.1, c.2, rfl⟩
  have hs : Function.Surjective (I.liftQ (Submodule.factor hle) hI) := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.factor_surjective hle y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  refine (Module.length_le_of_surjective _ hs).trans (h1.trans (le_of_eq ?_))
  rw [lenOl]
  ring
end Formalism.MainNotions.EmbeddingTypes
