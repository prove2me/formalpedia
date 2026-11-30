-- Prove2me | solution 1 for GlobalTheory.T.separatedEmbeddings_directions_typedBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:06:40.699131+00:00
-- url     : https://prove2.me/submissions/747f304e-a7f2-4e52-a589-e10a94a41918

import Mathlib
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasis
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasisStatement
import Theorems.hex_dc.hex_4f.Thm_GlobalTheory_SeparatedDirections_directions_typed_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → ∀ (A : Type) [Fintype A] (tau : A → (E →+* ℂ)), (∀ s s', s ≠ s' → ∃ x : 𝓞 E, V.v (emA3 io ι (tau s) x - emA3 io ι (tau s') x) = 0) → (∀ s (x : Fin (Dw.mult (tau s))) i, V.Ge 0 (ι (chartUnitVectors C3 ⟨tau s, x⟩ i))) ∧ (∀ s (x : Fin (Dw.mult (tau s))) (a : 𝓞 E), linAct (Y.B.A.act a) (fun i => ι (chartUnitVectors C3 ⟨tau s, x⟩ i)) = emA3 io ι (tau s) a • fun i => ι (chartUnitVectors C3 ⟨tau s, x⟩ i)) ∧ (∃ w : Fin (chD C3.ch) → (Σ s : A, Fin (Dw.mult (tau s))) → C, (∀ i q, V.Ge 0 (w i q)) ∧ ∀ q q' : (Σ s : A, Fin (Dw.mult (tau s))), ∑ i, ι (chartUnitVectors C3 ⟨tau q.1, q.2⟩ i) * w i q' = if q = q' then 1 else 0) ∧ ∀ s (v : Fin (chD C3.ch) → C), (∀ a : 𝓞 E, linAct (Y.B.A.act a) v = emA3 io ι (tau s) a • v) → ∃ b : Fin (Dw.mult (tau s)) → C, v = ∑ x, b x • fun i => ι (chartUnitVectors C3 ⟨tau s, x⟩ i) := by
  first | exact @GlobalTheory.SeparatedDirections.directions_typed_basis | exact GlobalTheory.SeparatedDirections.directions_typed_basis | (intros; apply GlobalTheory.SeparatedDirections.directions_typed_basis <;> assumption)
end _root_.GlobalTheory.T
