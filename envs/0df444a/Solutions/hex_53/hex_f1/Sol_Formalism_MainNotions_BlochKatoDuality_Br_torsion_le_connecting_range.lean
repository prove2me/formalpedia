-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.torsion_le_connecting_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:15.265767+00:00
-- url     : https://prove2.me/submissions/5a35344f-e6f4-4e7e-a193-1f25750092eb

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution {A : GRep G Qp LL O} (LA : Lattice (O := O) A.ρ) :
    Submodule.torsion O ↥(latticeFiniteCohomology PD LA) ≤ LinearMap.range (connectingMap PD LA) := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  obtain ⟨d, hd, hdx⟩ := x.2
  have ha0 : algebraMap O LL (a : O) ≠ 0 := by
    intro h
    exact (nonZeroDivisors.ne_zero a.2) ((IsFractionRing.injective O LL) (by rw [h, map_zero]))
  have h1 : (Submodule.Quotient.mk ((a : O) • d) : LatticeCohomology LA) = 0 := by
    have := congrArg Subtype.val ha
    rw [Submodule.Quotient.mk_smul]
    rw [show (Submodule.Quotient.mk d : LatticeCohomology LA) = x.1 from hdx]
    exact this
  rw [Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨t, ht, htd⟩ := h1
  have htd' : cob A.ρ t = (a : O) • (d : G → A.V) := htd
  have hv : cob A.ρ ((algebraMap O LL (a : O))⁻¹ • t) = (d : G → A.V) := by
    rw [map_smul, htd', ← algebraMap_smul LL (a : O) (d : G → A.V), smul_smul,
      inv_mul_cancel₀ ha0, one_smul]
  have hInv : (algebraMap O LL (a : O))⁻¹ • t ∈ coboundaryPreimage LA := by
    intro g
    have := congrFun hv g
    have h2 : A.ρ g ((algebraMap O LL (a : O))⁻¹ • t) - (algebraMap O LL (a : O))⁻¹ • t =
      (d : G → A.V) g := this
    rw [h2]
    exact d.2.2 g (Set.mem_univ g)
  refine ⟨⟨_, hInv⟩, ?_⟩
  apply Subtype.ext
  rw [← hdx]
  show Submodule.Quotient.mk (invariantsToCocycle LA ⟨_, hInv⟩) = Submodule.Quotient.mk d
  congr 1
  exact Subtype.ext hv
end Formalism.MainNotions.BlochKatoDuality.Br
