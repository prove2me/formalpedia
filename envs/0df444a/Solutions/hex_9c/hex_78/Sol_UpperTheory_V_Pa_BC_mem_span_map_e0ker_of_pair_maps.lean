-- Prove2me | solution 1 for UpperTheory.V.Pa.BC.mem_span_map_e0ker_of_pair_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:55:42.593138+00:00
-- url     : https://prove2.me/submissions/7025eba5-e242-49d7-966e-4a4bd0e5fad1

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ClosureBc
import Definitions.hex_0a.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PairMf
import Definitions.hex_d4.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_StarMap
import Definitions.hex_67.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_MemSpanMapE0kerOfPairMaps
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d5.hex_7a.Thm_UpperTheory_V_Pa_BC_closure_bc
import Theorems.hex_56.hex_48.Thm_UpperTheory_V_Pa_BC_pair_mf
import Theorems.hex_2a.hex_13.Thm_UpperTheory_V_Pa_BC_star_map
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct
private theorem mem_closureIdeal_of_mem {A G : Type} [CommRing A] [Group G] [TopologicalSpace G] (I : Ideal A)
    (S : Set (MonoidAlgebra A G)) (x : MonoidAlgebra A G) (hx : x ∈ S) : x ∈ closureIdeal I S := by
  unfold closureIdeal
  simp only [TwoSidedIdeal.mem_iInf]
  intro N H
  exact TwoSidedIdeal.subset_span (Or.inl (Or.inl hx))
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct
namespace UpperTheory.V.Pa.BC
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O O' : Type) [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [CharP (ResidueField O) l] [Algebra ℤ_[l] O] [CommRing O'] [IsLocalRing O'] [Algebra ℤ_[l] O'] (n : ℕ) (r : Resid F O n) (r' : Resid F O' n) (B B' : Type) [CommRing B] [Algebra O B] [IsCO O B] [CommRing B'] [Algebra O' B'] [IsCO O' B'] (u : Pair r B) (u' : Pair r' B') (g : B →+* B') [IsLocalHom g], PhiCond F.G₀ l → (∀ w, r'.Ip w = r.Ip w) → (∀ a : ℤ_[l], g (algebraMap O B (algebraMap ℤ_[l] O a)) = algebraMap O' B' (algebraMap ℤ_[l] O' a)) → u.Maps g u'.D u'.ψ → ∀ z ∈ augmentationIdealKernel u', z ∈ TwoSidedIdeal.span (MonoidAlgebra.mapRingHom F.G₀ g '' augmentationIdealKernel u) := by
  intro l _ F O O' _ _ _ _ _ _ _ _ n r r' B B' _ _ _ _ _ _ u u' g _ hPhi hIp hg hM z hz
  obtain ⟨hD, hψ⟩ := hM
  haveI : CompactSpace F.G₀ :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ F.η_open).isCompact
  obtain ⟨hfin, ⟨χ, h, hmap, hmf⟩, -⟩ := BC.pair_mf l F O n r B u hPhi
  haveI := hfin
  obtain ⟨-, hstar, hoEl⟩ := BC.star_map l F O O' B B' g hg
  have hz' : z ∈ (u.D.map g).chBar (pairGens u') := by
    rw [hD]
    exact hz
  have hψ' : ∀ v, u'.ψ v = fun i => pushCh g (u.ψ v i) := fun v => funext fun i => (hψ v i).symm
  have hin : ∀ x ∈ pairGens u, MonoidAlgebra.mapRingHom F.G₀ g x ∈
      TwoSidedIdeal.span (MonoidAlgebra.mapRingHom F.G₀ g '' {y | y ∈ u.D.chBar (pairGens u)}) :=
    fun x hx => TwoSidedIdeal.subset_span ⟨x, mem_closureIdeal_of_mem _ _ x (Or.inr hx), rfl⟩
  refine BC.closure_bc n h B B' F.G₀ u.D χ u.cont hmap hmf g (pairGens u) (pairGens u') ?_ z hz'
  intro y hy
  rcases hy with ⟨v, γ, hy | hy⟩ | ⟨w, γ, hγ, hy | hy⟩
  · have e := hin (F.oEl v (u.ψ v) γ) (Or.inl ⟨v, γ, Or.inl rfl⟩)
    rwa [hoEl, ← hψ', ← hy] at e
  · have e := hin (F.star O B n (F.oEl v (u.ψ v) γ)) (Or.inl ⟨v, γ, Or.inr rfl⟩)
    rwa [hstar, hoEl, ← hψ', ← hy] at e
  · rw [hIp] at hγ
    have e := hin (MonoidAlgebra.single γ 1 - 1) (Or.inr ⟨w, γ, hγ, Or.inl rfl⟩)
    rwa [map_sub, map_one, MonoidAlgebra.mapRingHom_single, map_one, ← hy] at e
  · rw [hIp] at hγ
    have e := hin (F.star O B n (MonoidAlgebra.single γ 1) - 1) (Or.inr ⟨w, γ, hγ, Or.inr rfl⟩)
    rwa [map_sub, map_one, hstar, MonoidAlgebra.mapRingHom_single, map_one, ← hy] at e
end UpperTheory.V.Pa.BC
