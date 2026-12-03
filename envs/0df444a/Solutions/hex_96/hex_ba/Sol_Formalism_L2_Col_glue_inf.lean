-- Prove2me | solution 1 for Formalism.L2.Col.glue_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:01:01.962204+00:00
-- url     : https://prove2.me/submissions/d7907b97-8167-4fc1-8f4c-8e5e547750b3

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {I J : Ideal (𝓞 E)} (hJI : ∀ p ∈ J, cO E p ∈ I) (hcop : ∃ e ∈ I, ∃ e' ∈ J, e + e' = 1)
    {N B : Submodule (𝓞 E) (Sp E n)} (hN : IsUnimodular (hStd E n) N) (hBN : B ≤ N) (hIN : I • N ≤ B) :
    (B ⊔ I • dual (hStd E n) B) ⊓ N = B := by
  apply le_antisymm
  · rintro y ⟨hy', hyN⟩
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 hy'
    have hzN : z ∈ N := by
      have := N.sub_mem hyN (hBN hb)
      rwa [add_sub_cancel_left] at this
    obtain ⟨e, he, e', he', hee⟩ := hcop
    have hz1 : e • z ∈ B := hIN (Submodule.smul_mem_smul he hzN)
    have hz2 : e' • z ∈ B := by
      refine hIN ?_
      refine Submodule.smul_induction_on hz (fun r hr u hu => ?_) (fun a b ha hb => ?_)
      · rw [smul_comm]
        exact Submodule.smul_mem_smul hr (conj_smul_dual_mem hN hIN (hJI e' he') hu)
      · rw [smul_add]
        exact add_mem ha hb
    have e1 : z = e • z + e' • z := by rw [← add_smul, hee, one_smul]
    rw [e1]
    exact B.add_mem hb (B.add_mem hz1 hz2)
  · exact le_inf le_sup_left hBN
end Formalism.L2.Col
