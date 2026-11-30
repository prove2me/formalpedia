-- Prove2me | solution 1 for GlobalTheory.NestQVal.pt_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:15:50.765577+00:00
-- url     : https://prove2.me/submissions/b4a09b54-fe4a-4919-8785-9b793351d204

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QvalAddTower
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.NestQVal
attribute [local instance] GlobalTheory.TorusExt.gtGroup
namespace GlobalTheory.NestQVal
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D₀ : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
    {N : NumD F} (ν : NumOf D₀ F N) (h1 : ∀ g, ∃! c, ν.Pt g c)
    (h2 : ∀ g g' g'' c c' c'', ν.Pt g c → ν.Pt g' c' → ν.Pt g'' c'' → (GtPtF.IsAdd g g' g'' ↔ c'' = c * c'))
    {g : GtPtF D₀ F} {c : N.Gt} (hc : ν.Pt g c) (m : ℕ) : ν.Pt (m • g) (c ^ m) := by
  induction m with
  | zero =>
    obtain ⟨z, hz, -⟩ := h1 0
    have e : z = z * z := (h2 0 0 0 z z z hz hz hz).1 ((GlobalTheory.TorusExt.isAdd_iff_eq _ _ _).2 (add_zero _).symm)
    have e' : z = 1 := left_eq_mul.1 e
    rw [zero_nsmul, pow_zero, ← e']
    exact hz
  | succ m ih =>
    obtain ⟨z, hz, -⟩ := h1 ((m + 1) • g)
    have e : z = c ^ m * c :=
      (h2 _ _ _ _ _ _ ih hc hz).1 ((GlobalTheory.TorusExt.isAdd_iff_eq _ _ _).2 (succ_nsmul g m))
    rw [pow_succ, ← e]
    exact hz
end GlobalTheory.NestQVal
