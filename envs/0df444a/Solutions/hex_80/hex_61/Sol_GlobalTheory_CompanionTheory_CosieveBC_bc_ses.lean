-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CosieveBC.bc_ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:45.613387+00:00
-- url     : https://prove2.me/submissions/bb83f7e7-9cbb-493c-81aa-82eaa57c3357

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
import Theorems.hex_f1.hex_65.Thm_GlobalTheory_CompanionTheory_CosieveBC_bal_mapH
import Theorems.hex_c2.hex_01.Thm_GlobalTheory_CompanionTheory_CosieveBC_sq_mapH
import Theorems.hex_fa.hex_e0.Thm_GlobalTheory_CompanionTheory_CosieveBC_les_pair
import Theorems.hex_81.hex_55.Thm_GlobalTheory_CompanionTheory_CosieveBC_tens_subsingleton
import Theorems.hex_9c.hex_7e.Thm_GlobalTheory_CompanionTheory_CosieveBC_bal_unit
import Theorems.hex_b7.hex_7e.Thm_GlobalTheory_CompanionTheory_CosieveBC_exact_of_inj
import Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_CosieveBC_tens_five


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
open CrystallineSemistableComparison.CechClassBoundaries
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {ι : Type} {N : ι → Type}
  [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
namespace GlobalTheory.CompanionTheory.CosieveBC
theorem _root_.solution [Fintype ι] [DecidableEq ι] [∀ i, Module.Flat R (N i)] {A B D : ι → Cx.{w} R} {A' B' D' : Cx.{w'} R'}
    (f : ∀ i, Cx.Hom (A i) (B i) (RingHom.id R)) (g : ∀ i, Cx.Hom (B i) (D i) (RingHom.id R))
    (f' : Cx.Hom A' B' (RingHom.id R')) (g' : Cx.Hom B' D' (RingHom.id R'))
    (hf : ∀ i n, Function.Injective ((f i).f n)) (hfg : ∀ i n, Function.Exact ((f i).f n) ((g i).f n))
    (hg : ∀ i n, Function.Surjective ((g i).f n))
    (hf' : ∀ n, Function.Injective (f'.f n)) (hfg' : ∀ n, Function.Exact (f'.f n) (g'.f n))
    (hg' : ∀ n, Function.Surjective (g'.f n))
    (φA : ∀ i, N i → Cx.Hom (A i) A' σ) (φB : ∀ i, N i → Cx.Hom (B i) B' σ) (φD : ∀ i, N i → Cx.Hom (D i) D' σ)
    (lA : Lin φA) (lB : Lin φB) (lD : Lin φD)
    (c1 : ∀ i m k x, (φB i m).f k ((f i).f k x) = f'.f k ((φA i m).f k x))
    (c2 : ∀ i m k x, (φD i m).f k ((g i).f k x) = g'.f k ((φB i m).f k x)) :
    (BC φB → BC φD → BC φA) ∧ (BC φA → BC φD → BC φB) := by
  obtain ⟨δ, δ', i0, e1, e2, e3, i0', e1', e2', e3', hδ⟩ :=
    les_pair f g f' g' hf hfg hg hf' hfg' hg' φA φB φD c1 c2
  have s1 := fun i m k z => sq_mapH (f i) f' (φA i m) (φB i m) (c1 i m) k z
  have s2 := fun i m k z => sq_mapH (g i) g' (φB i m) (φD i m) (c2 i m) k z
  refine ⟨fun tB tD j => ?_, fun tA tD j => ?_⟩
  · cases j with
    | zero =>
      exact tens_five (M₁ := fun _ => PUnit) (M₂ := fun _ => PUnit) (P₁ := PUnit) (P₂ := PUnit)
        (fun _ => 0) (fun _ => 0) (fun i => (f i).mapH 0) (fun i => (g i).mapH 0)
        0 0 (f'.mapH 0).toAddMonoidHom (g'.mapH 0).toAddMonoidHom
        (fun i y => ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩, fun _ => rfl⟩)
        (fun i => exact_of_inj _ _ (fun _ => rfl) (map_zero _) (i0 i)) (fun i => e1 i 0)
        (fun y => ⟨fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩, fun _ => rfl⟩)
        (exact_of_inj _ _ (fun _ => rfl) (map_zero (f'.mapH 0)) i0') (e1' 0)
        bal_unit bal_unit (bal_mapH lA 0) (bal_mapH lB 0) (bal_mapH lD 0)
        (fun _ _ _ => rfl) (fun i n x => (map_zero ((φA i n).mapH 0)).symm)
        (fun i n x => s1 i n 0 x) (fun i n x => s2 i n 0 x)
        (tens_subsingleton _) (tens_subsingleton _) (tB 0) (tD 0)
    | succ j =>
      exact tens_five (fun i => (g i).mapH j) (fun i => δ i j) (fun i => (f i).mapH (j + 1)) (fun i => (g i).mapH (j + 1))
        (g'.mapH j).toAddMonoidHom (δ' j).toAddMonoidHom (f'.mapH (j + 1)).toAddMonoidHom (g'.mapH (j + 1)).toAddMonoidHom
        (fun i => e2 i j) (fun i => e3 i j) (fun i => e1 i (j + 1)) (e2' j) (e3' j) (e1' (j + 1))
        (bal_mapH lB j) (bal_mapH lD j) (bal_mapH lA (j + 1)) (bal_mapH lB (j + 1)) (bal_mapH lD (j + 1))
        (fun i n x => s2 i n j x) (fun i n x => hδ i n j x) (fun i n x => s1 i n (j + 1) x) (fun i n x => s2 i n (j + 1) x)
        (tB j) (tD j) (tB (j + 1)) (tD (j + 1))
  · cases j with
    | zero =>
      exact tens_five (M₁ := fun _ => PUnit) (P₁ := PUnit)
        (fun _ => 0) (fun i => (f i).mapH 0) (fun i => (g i).mapH 0) (fun i => δ i 0)
        0 (f'.mapH 0).toAddMonoidHom (g'.mapH 0).toAddMonoidHom (δ' 0).toAddMonoidHom
        (fun i => exact_of_inj _ _ (fun _ => rfl) (map_zero _) (i0 i)) (fun i => e1 i 0) (fun i => e2 i 0)
        (exact_of_inj _ _ (fun _ => rfl) (map_zero (f'.mapH 0)) i0') (e1' 0) (e2' 0)
        bal_unit (bal_mapH lA 0) (bal_mapH lB 0) (bal_mapH lD 0) (bal_mapH lA 1)
        (fun i n x => (map_zero ((φA i n).mapH 0)).symm) (fun i n x => s1 i n 0 x) (fun i n x => s2 i n 0 x)
        (fun i n x => hδ i n 0 x)
        (tens_subsingleton _) (tA 0) (tD 0) (tA 1)
    | succ j =>
      exact tens_five (fun i => δ i j) (fun i => (f i).mapH (j + 1)) (fun i => (g i).mapH (j + 1)) (fun i => δ i (j + 1))
        (δ' j).toAddMonoidHom (f'.mapH (j + 1)).toAddMonoidHom (g'.mapH (j + 1)).toAddMonoidHom (δ' (j + 1)).toAddMonoidHom
        (fun i => e3 i j) (fun i => e1 i (j + 1)) (fun i => e2 i (j + 1)) (e3' j) (e1' (j + 1)) (e2' (j + 1))
        (bal_mapH lD j) (bal_mapH lA (j + 1)) (bal_mapH lB (j + 1)) (bal_mapH lD (j + 1)) (bal_mapH lA (j + 2))
        (fun i n x => hδ i n j x) (fun i n x => s1 i n (j + 1) x) (fun i n x => s2 i n (j + 1) x)
        (fun i n x => hδ i n (j + 1) x)
        (tD j) (tA (j + 1)) (tD (j + 1)) (tA (j + 2))
end GlobalTheory.CompanionTheory.CosieveBC
