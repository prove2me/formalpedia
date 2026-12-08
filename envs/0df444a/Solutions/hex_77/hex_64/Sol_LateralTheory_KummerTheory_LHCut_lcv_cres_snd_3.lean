-- Prove2me | solution 3 for LateralTheory.KummerTheory.LHCut.lcv_cres_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:37.35781+00:00
-- url     : https://prove2.me/submissions/aca43408-91a6-4558-83af-100bed4abec9

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_5f.hex_88.Def_Development_EtaleCohomology_KummerTheory_EtaleLerayHirschConeSourceComponentVanishesAfter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ] {I J K : Cx Λ} {X S : Scheme.{0}} {r : ℕ → ℕ} {M : ℕ}
  (μ : Pair I J K) (p : X ⟶ S) (γ : ∀ a : ℕ, Fin (r a) → Sec (I.X (a : ℤ)) X)
theorem solution {j : ℤ} {V U : Over S} (g : V ⟶ U) (x : Cone J K p r M j U) :
    (cres g x).2 = Sec.res (rst p g) x.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cres; try unfold Sec.res; try unfold rst; first | rfl | simp_all | ring | omega | grind | aesop)
