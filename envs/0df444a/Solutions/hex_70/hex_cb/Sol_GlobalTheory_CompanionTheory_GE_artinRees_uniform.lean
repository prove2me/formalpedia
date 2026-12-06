-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.artinRees_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:48:05.08753+00:00
-- url     : https://prove2.me/submissions/10cd75cb-a845-44c8-a1e0-9ea96a7be2d6

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_le_of_secs_basicOpen
import Theorems.hex_8c.hex_62.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_local_step
import Theorems.hex_68.hex_2f.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_exists_const_of_finite
import Theorems.hex_4c.hex_e8.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_const_mono
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub
import Theorems.hex_88.hex_22.Thm_GlobalTheory_CompanionTheory_GE_secs_pullback_arrow
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
open GlobalTheory.CompanionTheory.GE.ArtinRees
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
    [X.Over (Spec (.of A))] [IsLocallyNoetherian X] [CompactSpace X] {E : X.Modules}
    (hE : IsCoherent E) (D : Subobject E) (hD : (D : X.Modules).IsQuasicoherent) :
    ∃ k : ℕ, ∀ n : ℕ, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n) := by
  haveI : E.IsQuasicoherent := hE.1
  have hc : ∀ U : X.affineOpens, ∃ k : ℕ, ∀ (n : ℕ) (x : Γ((D : X.Modules), (U : X.Opens))),
      D.arrow.app (U : X.Opens) x ∈ (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ (n + k)) • ⊤ :
        Submodule Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) →
      x ∈ (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ n) • ⊤ :
        Submodule Γ(X, (U : X.Opens)) Γ((D : X.Modules), (U : X.Opens))) := fun U ↦ by
    haveI := hE.2 (U : X.Opens) U.2
    haveI := IsLocallyNoetherian.component_noetherian U
    exact exists_const_of_finite I D (U : X.Opens)
  choose c hc using hc
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, ((U : X.Opens) : Set X) := by
    intro x _
    obtain ⟨U, ⟨V, hV, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hxU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ ((U : X.Opens) : Set X)) (fun U ↦ (U : X.Opens).isOpen) hcov
  refine ⟨t.sup c, fun n ↦ ?_⟩
  rw [Subobject.inf_eq_map_pullback]
  refine leOfHom ((Subobject.map D.arrow).map (homOfLE ?_))
  refine le_of_secs_basicOpen _ _ (↑t : Set X.affineOpens) ?_ ?_
  · intro x
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨U, hU, hxU⟩
  · intro U hU f y hy
    rw [secs_pullback_arrow, secs_powSub I E inferInstance _ _ (U.2.basicOpen f)] at hy
    rw [secs_powSub I (D : X.Modules) hD _ _ (U.2.basicOpen f)]
    haveI := hD
    exact local_step I D U.2 (t.sup c)
      (const_mono I D (U : X.Opens) (Finset.le_sup (f := c) hU) (hc U)) f n y hy
end GlobalTheory.CompanionTheory.GE
