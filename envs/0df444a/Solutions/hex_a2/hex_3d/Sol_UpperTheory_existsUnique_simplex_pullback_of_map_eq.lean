-- Prove2me | solution 1 for UpperTheory.existsUnique_simplex_pullback_of_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:30:53.459856+00:00
-- url     : https://prove2.me/submissions/40d85e3e-45f5-4d1c-8cab-40501ee2f904

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsUniqueSimplexPullbackOfMapEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory
theorem _root_.solution :
    ∀ {X Y Z : Spc} (f : X ⟶ Z) (g : Y ⟶ Z) (n : ℕ) (U : Scheme.{0}) (s : Sx X n U) (t : Sx Y n U),
        Sx.map f s = Sx.map g t →
        ∃! z : Sx (pullback f g) n U, Sx.map (pullback.fst f g) z = s ∧ Sx.map (pullback.snd f g) z = t := by
  intro X Y Z f g n U s t h
  let G : Spc ⥤ Type := (evaluation SimplexCategoryᵒᵖ PSh).obj (op (SimplexCategory.mk n)) ⋙
    (evaluation Scheme.{0}ᵒᵖ Type).obj (op U)
  have sq : IsPullback (G.map (pullback.fst f g)) (G.map (pullback.snd f g)) (G.map f) (G.map g) :=
    (IsPullback.of_hasPullback f g).map G
  obtain ⟨z, h1, h2⟩ := Types.exists_of_isPullback sq s t h
  refine ⟨z, ⟨h1, h2⟩, ?_⟩
  rintro z' ⟨h1', h2'⟩
  exact Types.ext_of_isPullback sq (h1'.trans h1.symm) (h2'.trans h2.symm)
end UpperTheory
