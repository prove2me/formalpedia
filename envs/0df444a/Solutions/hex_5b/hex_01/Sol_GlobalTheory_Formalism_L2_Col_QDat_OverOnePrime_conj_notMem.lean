-- Prove2me | solution 1 for GlobalTheory.Formalism.L2.Col.QDat.OverOnePrime.conj_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:33.246479+00:00
-- url     : https://prove2.me/submissions/979277e9-ba64-4890-a73a-b8651f312b2d

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Theorems.hex_e2.hex_a0.Thm_GlobalTheory_Formalism_L2_Col_QDat_overOnePrime_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.L2.DIV _root_.Formalism.FrobeniusOrbits
namespace GlobalTheory.Formalism.L2.Col
namespace QDat.OverOnePrime
theorem _root_.solution {X : Fields} {Z : QDat X} {p : ℕ} (h : QDat.OverOnePrime Z p)
    {P P' : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Z.Q) (hP' : P' ∈ Z.Q) (h1 : ((p : ℕ) : 𝓞 X.E) ∈ P.asIdeal)
    (h2 : ((p : ℕ) : 𝓞 X.E) ∈ P'.asIdeal) {x : 𝓞 X.E} (hx : (x : X.E) ∈ X.Kq) (hc : IsCoprime x (X.conjO x))
    (hxP : x ∈ P.asIdeal) : X.conjO x ∉ P'.asIdeal := by
  intro hb
  have ha := (QDat.overOnePrime_iff Z p).1 h P hP P' hP' h1 h2 x hx hxP
  obtain ⟨u, v, huv⟩ := hc
  exact P'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (huv ▸ add_mem (Ideal.mul_mem_left _ u ha) (Ideal.mul_mem_left _ v hb)))
end QDat.OverOnePrime
end GlobalTheory.Formalism.L2.Col
