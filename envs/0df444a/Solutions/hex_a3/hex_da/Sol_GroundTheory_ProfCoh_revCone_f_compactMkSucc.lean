-- Prove2me | solution 1 for GroundTheory.ProfCoh.revCone_f_compactMkSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:45:39.276549+00:00
-- url     : https://prove2.me/submissions/a41fe92e-c231-4a2b-b45b-92d2f8160b44

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (x : (cochainsComplex A).X (n + 1))
    (y : (piComplex fun v => cochainsComplex (Aᵥ v)).X n) :
    ((revCone φ A Aᵥ a).f (n + 1)).hom (compactMkSucc φ A Aᵥ a x y) =
      compactMkSucc φ A Aᵥ a (((revLC A).f (n + 1)).hom x) (((piMap fun v => revLC (Aᵥ v)).f n).hom y) :=
  rfl
end GroundTheory.ProfCoh
