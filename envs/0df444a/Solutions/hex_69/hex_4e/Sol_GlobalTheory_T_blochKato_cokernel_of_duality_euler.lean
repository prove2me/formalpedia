-- Prove2me | solution 1 for GlobalTheory.T.blochKato_cokernel_of_duality_euler
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:12:40.316458+00:00
-- url     : https://prove2.me/submissions/b36bf6a3-f95b-4dfa-a4ae-a6fc2058980a

import Mathlib
import Definitions.hex_78.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEuler
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_e0.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEulerStatement
import Theorems.hex_43.hex_86.Thm_GlobalTheory_T_finrank_periodFunctor_coeff_baseChange
import Theorems.hex_a3.hex_30.Thm_GlobalTheory_TateDualFil_exists_ext_pairing
import Theorems.hex_73.hex_39.Thm_GlobalTheory_TateDualFil_extRep_tmul
import Theorems.hex_6b.hex_13.Thm_GlobalTheory_TateDualFil_tateDual_split
import Theorems.hex_ba.hex_a7.Thm_GlobalTheory_exists_finExt_embedding_splitting
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part2a
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']
theorem basis_repr_left_eq_pairing {ι : Type} [Fintype ι] [DecidableEq ι] (P : V →ₗ[LL] V' →ₗ[LL] LL)
    (b : Basis ι LL V) (b' : Basis ι LL V') (hδ : ∀ i j, P (b i) (b' j) = if i = j then 1 else 0)
    (x : V) (i : ι) : b.repr x i = P x (b' i) := by
  have h : P x (b' i) = ∑ j, b.repr x j * P (b j) (b' i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h, Finset.sum_eq_single i]
  · rw [hδ, if_pos rfl, mul_one]
  · intro j _ hj
    rw [hδ, if_neg hj, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
end Part2a
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part2a
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']
theorem basis_repr_right_eq_pairing {ι : Type} [Fintype ι] [DecidableEq ι] (P : V →ₗ[LL] V' →ₗ[LL] LL)
    (b : Basis ι LL V) (b' : Basis ι LL V') (hδ : ∀ i j, P (b i) (b' j) = if i = j then 1 else 0)
    (y : V') (j : ι) : b'.repr y j = P (b j) y := by
  have h : P (b j) y = ∑ k, b'.repr y k * P (b j) (b' k) := by
    conv_lhs => rw [← b'.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [h, Finset.sum_eq_single j]
  · rw [hδ, if_pos rfl, mul_one]
  · intro k _ hk
    rw [hδ, if_neg (Ne.symm hk), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
end Part2a
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section AlgA
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']
end AlgA
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part2a
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']
theorem toDual_apply_alt [FiniteDimensional LL V] [FiniteDimensional LL V']
    (P : V →ₗ[LL] V' →ₗ[LL] LL) (h2 : ∀ y, (∀ x, P x y = 0) → y = 0)
    (h3 : finrank LL V = finrank LL V') (y : V') (x : V) : toDual_of_pairing P h2 h3 y x = P x y := rfl
end Part2a
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part2a
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']
theorem dualS_lattice [FiniteDimensional LL V] [FiniteDimensional LL V']
    (P : V →ₗ[LL] V' →ₗ[LL] LL) (_h1 : ∀ x, (∀ y, P x y = 0) → x = 0)
    (h2 : ∀ y, (∀ x, P x y = 0) → y = 0) (h3 : finrank LL V = finrank LL V')
    (T : Submodule O V) (hfg : T.FG) (hsp : Submodule.span LL (T : Set V) = ⊤) :
    (dualS P T).FG ∧ Submodule.span LL ((dualS P T : Submodule O V') : Set V') = ⊤ ∧
      dualS P.flip (dualS P T) = T := by
  classical
  have : Submodule.IsLattice LL T := ⟨hfg, hsp⟩
  have : Module.Free O T := lat_free T hfg hsp
  have : Module.Finite O T := Module.Finite.iff_fg.2 hfg
  let b := Module.Free.chooseBasis O T
  let bV := b.extendOfIsLattice LL
  have hbV : ∀ i, bV i = (b i : V) := fun i => by simp [bV]
  let bV' := bV.dualBasis.map (toDual_of_pairing P h2 h3).symm
  have hδ : ∀ i j, P (bV i) (bV' j) = if i = j then 1 else 0 := by
    intro i j
    rw [← toDual_apply_alt P h2 h3]
    simp [bV', Finsupp.single_apply]
  have hT : ∀ x ∈ T, ∀ i, ∃ a : O, bV.repr x i = algebraMap O LL a := by
    intro x hx i
    refine ⟨b.repr ⟨x, hx⟩ i, ?_⟩
    have hx' : x = ∑ k, algebraMap O LL (b.repr ⟨x, hx⟩ k) • bV k := by
      have := congrArg (Submodule.subtype T) (b.sum_repr ⟨x, hx⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at this
      refine this.symm.trans ?_
      exact Finset.sum_congr rfl fun k _ => by rw [hbV, algebraMap_smul]
    have h := congrFun (bV.repr_sum_self fun k => algebraMap O LL (b.repr ⟨x, hx⟩ k)) i
    rw [← hx'] at h
    exact h
  have hmemT : ∀ x : V, (∀ i, ∃ a : O, bV.repr x i = algebraMap O LL a) → x ∈ T := by
    intro x hx
    rw [← bV.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha⟩ := hx i
    rw [ha, algebraMap_smul, hbV]
    exact T.smul_mem a (b i).2
  have hb' : ∀ j, bV' j ∈ dualS P T := by
    intro j x hx
    rw [← basis_repr_left_eq_pairing P bV bV' hδ]
    exact hT x hx j
  have heq : dualS P T = Submodule.span O (Set.range bV') := by
    apply le_antisymm
    · intro y hy
      rw [← bV'.sum_repr y]
      refine Submodule.sum_mem _ fun j _ => ?_
      obtain ⟨a, ha⟩ := hy (bV j) (by rw [hbV]; exact (b j).2)
      rw [basis_repr_right_eq_pairing P bV bV' hδ, ha, algebraMap_smul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hb' j
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact Submodule.fg_span (Set.finite_range _)
  · rw [eq_top_iff, ← bV'.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact hb' j
  · apply le_antisymm
    · intro x hx
      apply hmemT
      intro i
      rw [basis_repr_left_eq_pairing P bV bV' hδ]
      exact hx (bV' i) (hb' i)
    · intro x hx y hy
      exact hy x hx
end Part2a
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part2b
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
theorem isDual1_flip {A A' : GRep G Qp LL O} {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL}
    (h : IsDual1 PD A.ρ A'.ρ P) : IsDual1 PD A'.ρ A.ρ P.flip := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun g x y => by simpa using h1 g y x, fun x hx => h3 x hx, fun y hy => h2 y hy, h4.symm⟩
end Part2b
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part2b
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
theorem isDualLat1_flip {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ}
    {LA' : Lattice (O := O) A'.ρ} {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL}
    (h : IsDualLat1 PD LA LA' P) : IsDualLat1 PD LA' LA P.flip := by
  refine ⟨isDual1_flip PD h.1, fun y => ?_⟩
  obtain ⟨_, h1, h2, h3⟩ := h.1
  have hL' : LA'.T = dualS P LA.T := by
    ext z
    exact h.2 z
  have hdd := (dualS_lattice P h1 h2 h3 LA.T LA.fg LA.span).2.2
  show y ∈ LA.T ↔ y ∈ dualS P.flip LA'.T
  rw [hL', hdd]
end Part2b
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part4
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable {A A' : GRep G Qp LL O}
section Fix
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL)
theorem lattice_cocycle_mul (d : ↥(latticeCocycles LA)) (g h : G) :
    evT LA (g * h) d = evT LA g d + actT LA g (evT LA h d) := by
  exact Subtype.ext (d.2.1.2 g h)
end Fix
end Part4
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part4
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable {A A' : GRep G Qp LL O}
theorem torsionPairing_equivariant {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) (g : G)
    (w : A'.V ⧸ LA'.T) (t : ↥LA.T) :
    torsionPairing PD hd L1 hL1 (repD LA' g w) (actT LA g t) = repD L1 g (torsionPairing PD hd L1 hL1 w t) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  show (Submodule.Quotient.mk (P (A.ρ g (t : A.V)) (A'.ρ g v)) : LL ⧸ L1.T) =
    repD L1 g (Submodule.Quotient.mk (P (t : A.V) v))
  rw [hd.1.1 g (t : A.V) v]
  rfl
end Part4
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem inv_smul_smul {a : O} (ha : a ≠ 0) (v : A.V) :
    (algebraMap O LL a)⁻¹ • a • v = v := by
  have : algebraMap O LL a ≠ 0 := fun h => ha (IsFractionRing.injective O LL (by rw [h, map_zero]))
  rw [← algebraMap_smul LL a v, smul_smul, inv_mul_cancel₀ this, one_smul]
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem liftQ_mem (L : Lattice (O := O) A.ρ) (I : Submodule O ↥L.T) (c : ↥L.T ⧸ I) :
    liftQ L I c ∈ L.T := (Submodule.Quotient.mk_surjective I c).choose.2
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem mem_aT {L : Lattice (O := O) A.ρ} {a : O} {x : ↥L.T} :
    x ∈ aT L a ↔ ∃ y : ↥L.T, x = a • y := by
  rw [aT, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, trivial, h.symm⟩⟩
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem liftQ_mk (L : Lattice (O := O) A.ρ) (a : O) (t : ↥L.T) :
    ∃ y : ↥L.T, liftQ L (aT L a) (Submodule.Quotient.mk t) = (t : A.V) + a • (y : A.V) := by
  have h := (Submodule.Quotient.mk_surjective (aT L a) (Submodule.Quotient.mk t)).choose_spec
  obtain ⟨y, hy⟩ := mem_aT.1 ((Submodule.Quotient.eq _).1 h)
  refine ⟨y, ?_⟩
  have := congrArg (fun z : ↥L.T => (z : A.V)) hy
  simp only [Submodule.coe_sub, Submodule.coe_smul] at this
  rw [← this, liftQ]
  abel
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
include ha
theorem cupQ_red_left (d : ↥(latticeCocycles LA)) (c' : G → ↥LA'.T ⧸ aT LA' a) (x : G × G) :
    (Submodule.Quotient.mk (cupQ LA LA' P a (redT LA _ d) c' x) : LL ⧸ L1.T) =
      torsionPairing PD hd L1 hL1 (repD LA' x.1 (io LA' a (c' x.2))) (evT LA x.1 d) := by
  obtain ⟨y, hy⟩ := liftQ_mk LA a (evT LA x.1 d)
  show Submodule.Quotient.mk (_ * P (liftQ LA _ (Submodule.Quotient.mk (evT LA x.1 d))) _) =
    Submodule.Quotient.mk (P (evT LA x.1 d : A.V) (A'.ρ x.1 (_ • liftQ LA' _ (c' x.2))))
  rw [hy, Submodule.Quotient.eq, map_smul, map_smul, ← smul_eq_mul, ← LinearMap.smul_apply,
    ← map_smul, smul_add, inv_smul_smul ha, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, add_sub_cancel_left, hL1]
  obtain ⟨z, hz⟩ := (hd.2 _).1 (LA'.stable x.1 _ (liftQ_mem LA' _ (c' x.2))) y y.2
  exact ⟨z, hz.symm⟩
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
include ha
theorem cupQ_red_right (c : G → ↥LA.T ⧸ aT LA a) (d' : ↥(latticeCocycles LA')) (x : G × G) :
    (Submodule.Quotient.mk (cupQ LA LA' P a c (redT LA' _ d') x) : LL ⧸ L1.T) =
      torsionPairing PD (isDualLat1_flip PD hd) L1 hL1 (io LA a (c x.1))
        (actT LA' x.1 (evT LA' x.2 d')) := by
  obtain ⟨y, hy⟩ := liftQ_mk LA' a (evT LA' x.2 d')
  show Submodule.Quotient.mk (_ * P _ (A'.ρ x.1 (liftQ LA' _ (Submodule.Quotient.mk (evT LA' x.2 d'))))) =
    Submodule.Quotient.mk (P (_ • liftQ LA _ (c x.1)) (A'.ρ x.1 (evT LA' x.2 d' : A'.V)))
  rw [hy, Submodule.Quotient.eq, map_smul, LinearMap.smul_apply, ← smul_eq_mul, ← map_smul,
    ← map_smul, smul_add, inv_smul_smul ha, map_add, map_add, map_smul, map_smul,
    add_sub_cancel_left, hL1]
  obtain ⟨z, hz⟩ := (hd.2 _).1 (LA'.stable x.1 _ y.2) _ (liftQ_mem LA _ (c x.1))
  exact ⟨z, hz.symm⟩
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem io_mk (L : Lattice (O := O) A.ρ) {a : O} (ha : a ≠ 0) (t : ↥L.T) :
    io L a (Submodule.Quotient.mk t) = Submodule.Quotient.mk ((algebraMap O LL a)⁻¹ • (t : A.V)) := by
  obtain ⟨y, hy⟩ := liftQ_mk L a t
  rw [io, hy, smul_add, inv_smul_smul ha, Submodule.Quotient.eq, add_sub_cancel_left]
  exact y.2
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem io_Z1D (L : Lattice (O := O) A.ρ) {a : O} (ha : a ≠ 0) (hI : StableSub L (aT L a))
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
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part4
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable {A A' : GRep G Qp LL O}
section Fix2
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL)
include hL1
theorem integers_isOpen (hopen : IsOpen (Set.range (algebraMap O LL))) : IsOpen (L1.T : Set LL) := by
  rw [hL1]
  exact hopen
end Fix2
end Part4
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
theorem locConst_mk {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] (T : Submodule O V) (hT : IsOpen (T : Set V)) {Z : Type}
    [TopologicalSpace Z] (f : Z → V) (hf : Continuous f) :
    IsLocallyConstant (fun z => (Submodule.Quotient.mk (f z) : V ⧸ T)) := by
  intro s
  have hset : (fun z => (Submodule.Quotient.mk (f z) : V ⧸ T)) ⁻¹' s =
      f ⁻¹' ⋃ v ∈ ((Submodule.Quotient.mk : V → V ⧸ T) ⁻¹' s), (fun w => v + w) '' (T : Set V) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro h
      exact ⟨f z, h, 0, T.zero_mem, add_zero _⟩
    · rintro ⟨v, hv, w, hw, hvw⟩
      have h1 : (Submodule.Quotient.mk (f z) : V ⧸ T) = Submodule.Quotient.mk v := by
        rw [← hvw, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero T).mpr hw, add_zero]
      rw [h1]
      exact hv
  rw [hset]
  exact hf.isOpen_preimage _ (isOpen_biUnion fun v _ => (Homeomorph.addLeft v).isOpenMap _ hT)
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
theorem pair_locConst (hopen : IsOpen (Set.range (algebraMap O LL))) (c : ↥(divisibleCocycles LA'))
    (d : ↥(latticeCocycles LA)) : IsLocallyConstant
      (fun g => torsionPairing PD hd L1 hL1 ((c : G → A'.V ⧸ LA'.T) g) (evT LA g d)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g₀
  obtain ⟨U₂, hU₂, hh₀, hc⟩ := (IsLocallyConstant.iff_exists_open _).1 c.2.1 g₀
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((c : G → A'.V ⧸ LA'.T) g₀)
  have hcont : Continuous fun g : G => P.flip v ((d : G → A.V) g) :=
    (IsModuleTopology.continuous_of_linearMap (P.flip v)).comp d.2.1.1
  obtain ⟨U₁, hU₁, hg₀, hf⟩ := (IsLocallyConstant.iff_exists_open _).1
    (locConst_mk L1.T (integers_isOpen PD L1 hL1 hopen) _ hcont) g₀
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hg₀, hh₀⟩, ?_⟩
  rintro g ⟨hg, hh⟩
  rw [hc g hh, ← hv]
  exact hf g hg
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
include hd hL1 ha
theorem cupQ_flip (hopen : IsOpen (Set.range (algebraMap O LL))) (hI : StableSub LA (aT LA a))
    {c : G → ↥LA.T ⧸ aT LA a} (hc : c ∈ quotientCocycles LA _ hI) (d' : ↥(latticeCocycles LA')) :
    CobO PD L1 (cupQ LA' LA P.flip a (redT LA' _ d') c) ↔
      CobO PD L1 (cupQ LA LA' P a c (redT LA' _ d')) := by
  have hz := io_Z1D LA ha hI hc
  have hfl := isDualLat1_flip PD hd
  have hsum : (fun x => (Submodule.Quotient.mk (cupQ LA' LA P.flip a (redT LA' _ d') c x) :
      LL ⧸ L1.T)) + (fun x => (Submodule.Quotient.mk (cupQ LA LA' P a c (redT LA' _ d') x) :
      LL ⧸ L1.T)) ∈ ReciprocityTheory.Def.B2 (repD L1) ⊤ := by
    refine (Submodule.neg_mem_iff _).1
      ⟨_, ⟨pair_locConst PD hfl L1 hL1 hopen ⟨_, hz⟩ d', fun _ => Submodule.mem_top⟩, ?_⟩
    funext x
    obtain ⟨g, h⟩ := x
    have e1 : io LA a (c (g * h)) = io LA a (c g) + repD LA g (io LA a (c h)) := hz.2 g h
    show repD L1 g (torsionPairing PD hfl L1 hL1 (io LA a (c h)) (evT LA' h d'))
      - torsionPairing PD hfl L1 hL1 (io LA a (c (g * h))) (evT LA' (g * h) d')
      + torsionPairing PD hfl L1 hL1 (io LA a (c g)) (evT LA' g d') =
      -(Submodule.Quotient.mk (cupQ LA' LA P.flip a (redT LA' _ d') c (g, h)) +
        Submodule.Quotient.mk (cupQ LA LA' P a c (redT LA' _ d') (g, h)))
    rw [cupQ_red_left PD hfl L1 hL1 ha, cupQ_red_right PD hd L1 hL1 ha, ← torsionPairing_equivariant, e1,
      lattice_cocycle_mul]
    simp only [map_add, LinearMap.add_apply]
    abel
  unfold CobO
  constructor
  · intro h
    exact (Submodule.add_mem_iff_right _ h).1 hsum
  · intro h
    exact (Submodule.add_mem_iff_left _ h).1 hsum
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part7
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
end Part7
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part7
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
end Part7
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem mem_HfQ (L : Lattice (O := O) A.ρ) (I : Submodule O ↥L.T) (hI : StableSub L I)
    (c : G → ↥L.T ⧸ I) :
    c ∈ HfQ PD L I hI ↔ ∃ d : ↥(latticeCocycles L), (d : G → A.V) ∈ latticeFiniteCocycles PD L ∧ c = redT L I d := by
  constructor
  · intro hc
    obtain ⟨_, ⟨d, hd, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have ht : cob A.ρ (t : A.V) ∈ latticeCocycles L :=
      ⟨coboundary_mem_cocycles A _, fun g _ => L.T.sub_mem (L.stable g _ t.2) t.2⟩
    refine ⟨d + ⟨_, ht⟩, (latticeFiniteCocycles PD L).add_mem hd ⟨ht, coboundary_mem_finite_cocycles PD A _⟩, ?_⟩
    rw [map_add]
    rfl
  · rintro ⟨d, hd, rfl⟩
    exact Submodule.mem_sup_left ⟨d, hd, rfl⟩
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section GalDefs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
theorem cobO_congr (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (z z' : G × G → LL)
    (h : ∀ x, (Submodule.Quotient.mk (z x) : LL ⧸ L1.T) = Submodule.Quotient.mk (z' x)) :
    CobO PD L1 z ↔ CobO PD L1 z' := by
  unfold CobO
  rw [show (fun x => (Submodule.Quotient.mk (z x) : LL ⧸ L1.T)) =
    fun x => (Submodule.Quotient.mk (z' x) : LL ⧸ L1.T) from funext h]
end GalDefs
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
namespace Formalism.MainNotions.BlochKatoDuality
namespace Br
section Part4
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
variable {A A' : GRep G Qp LL O}
section Fix
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL)
theorem cup_eq_pairing (c : ↥(divisibleCocycles LA')) (d : ↥(latticeCocycles LA)) :
    cupModuloIntegers PD hd L1 hL1 c d = fun x => (Submodule.Quotient.mk
      (cupLD LA' P (d : G → A.V) (c : G → A'.V ⧸ LA'.T) x) : LL ⧸ L1.T) := by
  funext x
  have hq : (c : G → A'.V ⧸ LA'.T) x.2 =
      Submodule.Quotient.mk (liftD LA' ((c : G → A'.V ⧸ LA'.T) x.2)) :=
    ((Submodule.Quotient.mk_surjective LA'.T _).choose_spec).symm
  show torsionPairing PD hd L1 hL1 (repD LA' x.1 ((c : G → A'.V ⧸ LA'.T) x.2)) (evT LA x.1 d) = _
  conv_lhs => rw [hq]
  rfl
end Fix
end Part4
end Br
end Formalism.MainNotions.BlochKatoDuality
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem mem_HfD (L : Lattice (O := O) A.ρ) (c : G → A.V ⧸ L.T) :
    c ∈ HfD PD L ↔ ∃ b ∈ finiteCocycles PD A.ρ, c = fun g => Submodule.Quotient.mk (b g) := by
  constructor
  · intro hc
    obtain ⟨_, ⟨d, hd, rfl⟩, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨d + cob A.ρ t, (finiteCocycles PD A.ρ).add_mem hd (coboundary_mem_finite_cocycles PD A _), rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact Submodule.mem_sup_left ⟨d, hd, rfl⟩
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
theorem mem_HfQ_iff_io (L : Lattice (O := O) A.ρ) {a : O} (ha : a ≠ 0) (hI : StableSub L (aT L a))
    (c : G → ↥L.T ⧸ aT L a) : c ∈ HfQ PD L _ hI ↔ (fun g => io L a (c g)) ∈ HfD PD L := by
  rw [mem_HfQ, mem_HfD]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(algebraMap O LL a)⁻¹ • (d : G → A.V), (finiteCocycles PD A.ρ).smul_mem _ hd.2, ?_⟩
    funext g
    exact io_mk L ha (evT L g d)
  · rintro ⟨b, hb, h⟩
    have key : ∀ g, ∃ t y : ↥L.T, c g = Submodule.Quotient.mk t ∧ a • b g = (t : A.V) - a • (y : A.V) := by
      intro g
      obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (c g)
      have h1 : io L a (c g) = Submodule.Quotient.mk (b g) := congrFun h g
      rw [← ht, io_mk L ha, Submodule.Quotient.eq] at h1
      refine ⟨t, ⟨_, h1⟩, ht.symm, ?_⟩
      show _ = (t : A.V) - a • (_ - b g)
      rw [smul_sub, smul_comm, inv_smul_smul ha, sub_sub_cancel]
    have hab : a • b ∈ finiteCocycles PD A.ρ := ((finiteCocycles PD A.ρ).restrictScalars O).smul_mem a hb
    have hT : a • b ∈ latticeCocycles L := by
      refine ⟨hab.1, fun g _ => ?_⟩
      obtain ⟨t, y, -, e⟩ := key g
      show a • b g ∈ L.T
      rw [e]
      exact L.T.sub_mem t.2 (L.T.smul_mem a y.2)
    refine ⟨⟨_, hT⟩, ⟨hT, hab⟩, ?_⟩
    funext g
    obtain ⟨t, y, hc, e⟩ := key g
    rw [hc]
    refine (Submodule.Quotient.eq _).2 (mem_aT.2 ⟨y, Subtype.ext ?_⟩)
    show (t : A.V) - a • b g = a • (y : A.V)
    rw [e, sub_sub_cancel]
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL] {A A' : GRep G Qp LL O}
variable {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    {P : A.V →ₗ[LL] A'.V →ₗ[LL] LL} (hd : IsDualLat1 PD LA LA' P)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL))) (hL1 : L1.T = OL O LL) {a : O} (ha : a ≠ 0)
include hd hL1 ha
theorem right_half (hO : GoodO (Qp := Qp) LL O) (hB : bkBCore PD) (hA : IsDR PD A.ρ)
    (hI : StableSub LA (aT LA a)) (hI' : StableSub LA' (aT LA' a))
    {c' : G → ↥LA'.T ⧸ aT LA' a} (hc' : c' ∈ quotientCocycles LA' _ hI') :
    c' ∈ HfQ PD LA' _ hI' ↔ ∀ c ∈ HfQ PD LA _ hI, CobO PD L1 (cupQ LA LA' P a c c') := by
  have hz := io_Z1D LA' ha hI' hc'
  have key : ∀ d : ↥(latticeCocycles LA), CobO PD L1 (cupLD LA' P d (fun g => io LA' a (c' g))) ↔
      CobO PD L1 (cupQ LA LA' P a (redT LA _ d) c') := fun d =>
    cobO_congr PD L1 _ _ fun x => by
      rw [cupQ_red_left PD hd L1 hL1 ha]
      exact (congrFun (cup_eq_pairing PD hd L1 hL1 ⟨_, hz⟩ d) x).symm
  rw [mem_HfQ_iff_io PD LA' ha, (hB LL O hO L1 hL1 A A' LA LA' P hA hd).1 _ hz]
  constructor
  · intro h c hc
    obtain ⟨d, hd', rfl⟩ := (mem_HfQ PD LA _ hI c).1 hc
    exact (key d).1 (h _ hd')
  · intro h d hd'
    exact (key ⟨d, hd'.1⟩).2 (h _ ((mem_HfQ PD LA _ hI _).2 ⟨⟨d, hd'.1⟩, hd', rfl⟩))
end Generic
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
section Main
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
theorem bkC_of_bkB (hB : bkBCore PD) (hD : drDualCore PD) : bkC PD := by
  intro LL _ _ _ O _ _ hO L1 hL1 A A' LA LA' P hA hd ϖ hϖ r hI hI' cup
  obtain ⟨hdom, hdvr, hfr⟩ := hO.1
  haveI := hO.2.2.2.1
  have ha : ϖ ^ r ≠ 0 := pow_ne_zero r hϖ.ne_zero
  have hcup : ∀ c c', cup c c' = cupQ LA LA' P (ϖ ^ r) c c' := fun c c' => by
    funext x
    simp only [cup, cupQ, map_pow, inv_pow]
  simp only [hcup]
  refine ⟨fun c hc => ?_, fun c' hc' => right_half PD hd L1 hL1 ha hO hB hA hI hI' hc'⟩
  rw [right_half PD (isDualLat1_flip PD hd) L1 hL1 ha hO hB (hD LL O hO A A' P hA hd.1) hI' hI hc]
  refine forall₂_congr fun c' hc' => ?_
  obtain ⟨d', -, rfl⟩ := (mem_HfQ PD LA' _ hI' c').1 hc'
  exact cupQ_flip PD hd L1 hL1 ha hO.2.2.2.2 hI hc d'
end Main
end GlobalTheory.CompanionTheory.BKTorsion
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.TateDualFil
section Period
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
theorem descend (L : Type) [Field L] [Algebra Qp L] [Algebra LL L] [IsScalarTower Qp LL L]
    [FiniteDimensional LL L] [FiniteDimensional LL V] [FiniteDimensional LL V']
    (H : ∀ (W : Type) [AddCommGroup W] [Module L W] [Module Qp W] [IsScalarTower Qp L W]
      [FiniteDimensional L W] (σ : Representation L G W)
      (W' : Type) [AddCommGroup W'] [Module L W'] [Module Qp W'] [IsScalarTower Qp L W']
      [FiniteDimensional L W'] (σ' : Representation L G W') (n : W →ₗ[L] W' →ₗ[L] L),
      Function.Bijective n → (∀ g x y, n (σ g x) (σ' g y) = ((cycLL PD L g : Lˣ) : L) * n x y) →
      IsDR PD σ → IsDR PD σ' ∧
        finrank L ↥(DdR PD σ' ⊓ FilV PD (LL := L) (V := W') 0) +
          finrank L ↥(DdR PD σ ⊓ FilV PD (LL := L) (V := W) 0) = finrank L ↥(DdR PD σ))
    (ρ : Representation LL G V) (ρ' : Representation LL G V') (m : V →ₗ[LL] V' →ₗ[LL] LL)
    (h : IsDR PD ρ) (hm : IsDual1 PD ρ ρ' m) :
    IsDR PD ρ' ∧
      finrank LL ↥(DdR PD ρ' ⊓ FilV PD (LL := LL) (V := V') 0) +
        finrank LL ↥(DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) 0) = finrank LL ↥(DdR PD ρ) := by
  have hbij : Function.Bijective m.flip := by
    have hi : Function.Injective m.flip := (injective_iff_map_eq_zero _).2 fun y hy =>
      hm.2.2.1 y fun x => LinearMap.congr_fun hy x
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
    rw [← hm.2.2.2]
    exact Subspace.dual_finrank_eq.symm
  obtain ⟨m', hm', hm''⟩ := exists_ext_pairing L m hbij
  obtain ⟨a1, -, -, ⟨a2, -⟩, a3, -⟩ := GlobalTheory.T.finrank_periodFunctor_coeff_baseChange PD LL L V (L ⊗[LL] V) ρ (extRep L ρ)
    (TensorProduct.mk LL L V 1) (TensorProduct.isBaseChange LL V L) (fun g x => rfl)
  obtain ⟨b1, -, -, ⟨b2, -⟩, b3, -⟩ := GlobalTheory.T.finrank_periodFunctor_coeff_baseChange PD LL L V' (L ⊗[LL] V') ρ' (extRep L ρ')
    (TensorProduct.mk LL L V' 1) (TensorProduct.isBaseChange LL V' L) (fun g x => rfl)
  have hχ : ∀ g, ((cycLL PD L g : Lˣ) : L) = algebraMap LL L ((cycLL PD LL g : LLˣ) : LL) := fun g =>
    IsScalarTower.algebraMap_apply Qp LL L _
  have hinv : ∀ g x y, m' (extRep L ρ g x) (extRep L ρ' g y) = ((cycLL PD L g : Lˣ) : L) * m' x y := by
    intro g x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', mul_add]
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
      | tmul b y =>
        rw [extRep_tmul, extRep_tmul, hm'', hm'', hm.1, map_mul, hχ]
        ring
  have hL : IsDR PD (extRep L ρ) := by
    rw [IsDR, a1, a2]; exact h
  obtain ⟨c1, c2⟩ := H _ (extRep L ρ) _ (extRep L ρ') m' hm' hinv hL
  refine ⟨by rw [IsDR, ← b1, ← b2]; exact c1, ?_⟩
  rw [← a2, ← a3, ← b3, c2]
end Period
end GlobalTheory.TateDualFil
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.TateDualFil
theorem tateDual (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
    [FiniteDimensional LL V] (ρ : Representation LL ↥(GK K) V)
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V']
    [FiniteDimensional LL V'] (ρ' : Representation LL ↥(GK K) V') (m : V →ₗ[LL] V' →ₗ[LL] LL)
    (h : IsDR (P.PD K) ρ) (hm : IsDual1 (P.PD K) ρ ρ' m) :
    IsDR (P.PD K) ρ' ∧
      finrank LL ↥(DdR (P.PD K) ρ' ⊓ FilV (P.PD K) (LL := LL) (V := V') 0) +
        finrank LL ↥(DdR (P.PD K) ρ ⊓ FilV (P.PD K) (LL := LL) (V := V) 0) =
          finrank LL ↥(DdR (P.PD K) ρ) := by
  obtain ⟨L, ⟨f⟩, hcard, -⟩ := GlobalTheory.exists_finExt_embedding_splitting l K LL
  have := L.2
  letI : Algebra LL ↥L.1 := f.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ_[l] LL ↥L.1 := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : FiniteDimensional LL ↥L.1 := Module.Finite.of_restrictScalars_finite ℚ_[l] LL ↥L.1
  exact descend (P.PD K) ↥L.1 (tateDual_split l P AI T K L hcard) ρ ρ' m h hm
end GlobalTheory.TateDualFil
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.TateDualFil
theorem main : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm8 D := by
  intro D l _ K
  refine ⟨fun LL _ _ _ O _ _ hO A A' m h hm => ?_, fun LL _ _ _ O _ _ hO A A' m h hm => ?_⟩
  · haveI := hO.2.1
    exact (tateDual l (D.loc l) (D.locA l) (D.locT l) K LL A.ρ A'.ρ m h hm).1
  · haveI := hO.2.1
    exact (tateDual l (D.loc l) (D.locA l) (D.locT l) K LL A.ρ A'.ρ m h hm).2
end GlobalTheory.TateDualFil
end
end
section
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
namespace GlobalTheory.CompanionTheory.BKTorsion
open Formalism.MainNotions.BlochKatoDuality.Br Formalism.MainNotions.LocalSituation
theorem main : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), bkACore ((D.loc l).PD K) →
      bkBCore ((D.loc l).PD K) → LocalSituation.bkC ((D.loc l).PD K) :=
  fun _ _ D l _ K _ hB => bkC_of_bkB _ hB (GlobalTheory.TateDualFil.main D l K).1
end GlobalTheory.CompanionTheory.BKTorsion
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
set_option maxHeartbeats 1000000
theorem solution : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), bkACore ((D.loc l).PD K) → bkBCore ((D.loc l).PD K) → LocalSituation.bkC ((D.loc l).PD K) := by
  first | exact @GlobalTheory.CompanionTheory.BKTorsion.main | exact GlobalTheory.CompanionTheory.BKTorsion.main | (intros; apply GlobalTheory.CompanionTheory.BKTorsion.main <;> assumption)
