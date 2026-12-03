-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.ext_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:05.275834+00:00
-- url     : https://prove2.me/submissions/589ce3b5-a860-4c30-9f19-608f15057f2c

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_da.hex_fe.Def_Formalism_HermitianLattices_DualOrthSum
import Definitions.hex_9b.hex_a4.Def_Formalism_HermitianLattices_NeighbourConstruct
import Definitions.hex_c4.hex_72.Def_Formalism_SatakeDualWeyl_StatementB
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d d' : Deco E n ST SG} (hd : d.Ok) (hd' : d'.Ok) (hN : d.N = d'.N)
    (hf : ∀ (P : ST), ∀ x ∈ d.N, d.f P x = d'.f P x)
    (hbe : ∀ (w : SG), ∀ x ∈ d.N, d.be w x = d'.be w x) : d = d' := by
  ext1
  · exact hN
  · funext P x
    by_cases hx : x ∈ d.at P.1
    · have hx' : x ∈ d'.at P.1 := by
        rw [Deco.at, ← hN]; exact hx
      obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hx
      apply mul_left_cancel₀ (mk_ne_zero hs)
      rw [← hd.f_smul P s x hx, ← hd'.f_smul P s x hx', hf P _ h]
    · have hx' : x ∉ d'.at P.1 := by
        rw [Deco.at, ← hN]; exact hx
      rw [hd.f_off P x hx, hd'.f_off P x hx']
  · funext w x
    by_cases hx : x ∈ d.at w.1
    · have hx' : x ∈ d'.at w.1 := by
        rw [Deco.at, ← hN]; exact hx
      obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hx
      have e := hbe w _ h
      rw [hd.be_smul w s x hx, hd'.be_smul w s x hx'] at e
      funext i
      exact mul_left_cancel₀ (mk_ne_zero hs) (congrFun e i)
    · have hx' : x ∉ d'.at w.1 := by
        rw [Deco.at, ← hN]; exact hx
      rw [hd.be_off w x hx, hd'.be_off w x hx']
end Deco.Ok
end Formalism.L2.Col
