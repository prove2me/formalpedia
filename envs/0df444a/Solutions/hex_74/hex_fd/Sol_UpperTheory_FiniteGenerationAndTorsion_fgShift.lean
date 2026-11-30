-- Prove2me | solution 1 for UpperTheory.FiniteGenerationAndTorsion.fgShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:06.416174+00:00
-- url     : https://prove2.me/submissions/ee759403-2bf9-4923-a3bd-211dcac3a252

import Definitions.hex_8f.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_TensTorsion
import Definitions.hex_0f.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_QuotientsEquivOfKerEq
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_aa.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_FinitelyGeneratedTorsion_FgShift
import Theorems.hex_c6.hex_da.Thm_UpperTheory_V_KH_hZero
import Theorems.hex_9f.hex_73.Thm_UpperTheory_V_KH_imageRep
import Theorems.hex_75.hex_bc.Thm_UpperTheory_V_KH_les
import Theorems.hex_04.hex_6b.Thm_UpperTheory_V_KH_permCard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory
namespace UpperTheory.FiniteGenerationAndTorsion
open UpperTheory.V.KH
private theorem fgOfFin (N : Type) [AddCommGroup N] [i : Module ℤ N] (h : Module.Finite ℤ N) :
    AddGroup.FG N := by
  obtain rfl : i = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  exact Module.Finite.iff_addGroup_fg.1 h
private theorem finOfFg (N : Type) [AddCommGroup N] [i : Module ℤ N] (h : AddGroup.FG N) :
    Module.Finite ℤ N := by
  obtain rfl : i = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  exact Module.Finite.iff_addGroup_fg.2 h
private theorem fgStep {P N Q : Type} [AddCommGroup P] [AddCommGroup N] [AddCommGroup Q]
    (u : P →+ N) (v : N →+ Q) (h : Function.Exact u v) [Finite P] (hQ : AddGroup.FG Q) :
    AddGroup.FG N := by
  have : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.2 hQ
  have : Module.Finite ℤ P := Module.Finite.of_finite
  have hr : LinearMap.range u.toIntLinearMap = LinearMap.ker v.toIntLinearMap := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    exact (h x).symm
  have : IsNoetherian ℤ N := isNoetherian_of_range_eq_ker _ _ hr
  exact Module.Finite.iff_addGroup_fg.1 inferInstance
private theorem fgBase (G : Type) [Group G] (X Y : Type) [MulAction G X] (A : ℕ) (M : Rep ℤ G)
    (e : permRep G X ⟶ M) (D : (Y →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)) (he : Function.Surjective e.hom)
    (hex : Function.Exact D e.hom) (ho : OrbLe G X A) :
    AddGroup.FG (groupHomology M 0) := by
  have := ho.1
  obtain ⟨φ⟩ := hZero G X M e (LinearMap.range D : Set (X →₀ ℤ)) he (fun f => by
    rw [Submodule.span_eq, LinearMap.mem_range]
    exact hex f)
  have hf := fgOfFin _ (inferInstance : Module.Finite ℤ ((MulAction.orbitRel.Quotient G X →₀ ℤ) ⧸
    Submodule.span ℤ (Finsupp.mapDomain
      (Quotient.mk (MulAction.orbitRel G X) : X → MulAction.orbitRel.Quotient G X) ''
        (LinearMap.range D : Set (X →₀ ℤ)))))
  exact AddGroup.fg_of_surjective (f := φ.symm.toAddMonoidHom) φ.symm.surjective
private theorem fg_homology_of_permutation_resolution (G : Type) [Group G] (A s : ℕ) (hs : 1 ≤ s) (m : ℕ) :
    ∀ (X : ℕ → Type) [∀ p, MulAction G (X p)]
      (d : ∀ p, permRep G (X (p + 1)) ⟶ permRep G (X p)) (M : Rep ℤ G) (e : permRep G (X 0) ⟶ M),
      Function.Surjective e.hom → Function.Exact (d 0).hom e.hom →
      (∀ p, p < m → Function.Exact (d (p + 1)).hom (d p).hom) →
      (∀ p, p ≤ m → OrbLe G (X p) A) → (∀ p, p ≤ m → StabLe G (X p) s) →
      AddGroup.FG (groupHomology M m) := by
  induction m with
  | zero =>
    intro X _ d M e he h0 _ ho _
    exact fgBase G (X 0) (X 1) A M e (d 0).hom.toLinearMap he h0 (ho 0 le_rfl)
  | succ m ih =>
    intro X _ d M e he h0 hx ho hst
    obtain ⟨K, p, i, hp, hi, hpi, hie⟩ := imageRep G _ _ _ (d 0) e h0
    have h1 : Function.Exact (d 1).hom p.hom := by
      intro y
      rw [← hx 0 (Nat.succ_pos m) y, ← hpi y]
      constructor
      · intro h; rw [h, map_zero]
      · intro h; exact hi (by rw [h, map_zero])
    have hK := ih (fun q => X (q + 1)) (fun q => d (q + 1)) K p hp h1
      (fun q hq => hx (q + 1) (by omega)) (fun q hq => ho (q + 1) (by omega))
      (fun q hq => hst (q + 1) (by omega))
    have hC := (permCard G s m A (X 0) (ho 0 (by omega)) (hst 0 (by omega)) hs).1
    obtain ⟨u, v, huv⟩ := (les G _ _ _ i e hi hie he m).2
    exact fgStep u v huv hK
end UpperTheory.FiniteGenerationAndTorsion
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory
open UpperTheory UpperTheory.FiniteGenerationAndTorsion
open UpperTheory.V.KH
namespace UpperTheory.FiniteGenerationAndTorsion
theorem _root_.solution : FgShift := by
  intro G _ A s m X _ d M e hs he h0 hx ho hst
  exact finOfFg _ (fg_homology_of_permutation_resolution G A s hs m X d M e he h0 hx ho hst)
end UpperTheory.FiniteGenerationAndTorsion
