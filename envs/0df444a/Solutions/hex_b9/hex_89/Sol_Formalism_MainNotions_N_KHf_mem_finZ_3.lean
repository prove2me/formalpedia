-- Prove2me | solution 3 for Formalism.MainNotions.N.KHf.mem_finZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:08:04.55116+00:00
-- url     : https://prove2.me/submissions/97ad9634-1208-4c34-ae2d-9d8ff343d05b

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] (e : FractionRing O ≃+* LL)
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
variable {Qp : Type} [Field Qp] [Algebra Qp LL]
variable [TopologicalSpace LL]
variable [Module O V] [IsScalarTower O (FractionRing O) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing O) W] [Module O W] [IsScalarTower O (FractionRing O) W]
variable {Γ G : Type} [Group Γ] [Group G]
variable [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR)
theorem solution (ρ : Representation O Γ V) (ι : G →* Γ) (c : Γ → V) :
    c ∈ finZ e PD ρ ι ↔ (fun g => (c (ι g) : TrV e V)) ∈ finiteCocycles PD (repL e ρ ι) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold TrV; try unfold finiteCocycles; try unfold repL; first | tauto | simp_all | grind | aesop)
