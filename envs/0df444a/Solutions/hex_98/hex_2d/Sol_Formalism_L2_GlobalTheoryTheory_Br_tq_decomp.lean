-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.tq_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:58.716137+00:00
-- url     : https://prove2.me/submissions/815a6125-4c00-4cfb-88c0-0405080099dc

import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
import Theorems.hex_84.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_Br_tq_zero
import Theorems.hex_e4.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_Br_tq_add
import Theorems.hex_c6.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_Br_tq_neg
import Theorems.hex_3d.hex_1d.Thm_Formalism_L2_GlobalTheoryTheory_Br_tq_tmul
import Theorems.hex_63.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_Br_tq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] (S₂ : Subring R)
variable {R S₂}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {m : ℕ} (b : Fin m → 𝓞 E) (hb : Submodule.span ℤ (Set.range b) = ⊤)
    {s : E ⊗[F] R} (hs : s ∈ tensInt (F := F) R (intOE E) S₂) : TQ R S₂ b s := by
  unfold tensInt at hs
  induction hs using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨x, ⟨e, rfl⟩⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩
    · exact tq_tmul b hb e S₂.one_mem
    · have h1 := tq_tmul (F := F) b hb (1 : 𝓞 E) hy
      simpa using h1
  | zero => exact tq_zero b
  | one =>
    have h1 := tq_tmul (F := F) b hb (1 : 𝓞 E) (S₂.one_mem)
    simpa [Algebra.TensorProduct.one_def] using h1
  | add x y _ _ hx hy => exact tq_add b hx hy
  | neg x _ hx => exact tq_neg b hx
  | mul x y _ _ hx hy => exact tq_mul b hb hx hy
end Formalism.L2.GlobalTheoryTheory.Br
