-- Prove2me | solution 1 for KStar.Schema.span_eq_top_of_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:01:53.816765+00:00
-- url     : https://prove2.me/submissions/bd8daa64-174e-4183-95f1-b60e72306d83

import Mathlib
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BurnsideEnd
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Schema
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
namespace KStar.Schema
theorem _root_.solution {A K : Type*} [CommRing A] [IsLocalRing A] [Field K]
    (π : A →+* K) (hπ : RingHom.ker π = IsLocalRing.maximalIdeal A) (s : Set (Matrix n n A))
    (hs : Submodule.span K ((fun m : Matrix n n A => m.map π) '' s) = ⊤) :
    Submodule.span A s = ⊤ := by
  classical
  obtain ⟨b, hb, hsp, hli⟩ := exists_linearIndependent K ((fun m : Matrix n n A => m.map π) '' s)
  rw [hs] at hsp
  let B : Module.Basis b K (Matrix n n K) := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hsp])
  let B' := B.reindex (B.indexEquiv (entryBasis n K))
  have hmem : ∀ p, ∃ w ∈ s, w.map π = B' p := fun p => by
    apply hb
    simp only [B', B, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact Subtype.property _
  choose w hw hwπ using hmem
  have hu : IsUnit ((entryBasis n K).det B') := (entryBasis n K).isUnit_det B'
  have hdet : π ((entryBasis n A).det w) = (entryBasis n K).det B' := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
    congr 1
    ext p q
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
      Module.Basis.toMatrix_apply, ← hwπ]
    rfl
  have hu' : IsUnit ((entryBasis n A).det w) := by
    by_contra hn
    have : (entryBasis n A).det w ∈ RingHom.ker π := by
      rw [hπ]; exact hn
    rw [RingHom.mem_ker, hdet] at this
    exact hu.ne_zero this
  have h2 := ((entryBasis n A).is_basis_iff_det.mpr hu').2
  rw [eq_top_iff, ← h2]
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact hw p
end KStar.Schema
