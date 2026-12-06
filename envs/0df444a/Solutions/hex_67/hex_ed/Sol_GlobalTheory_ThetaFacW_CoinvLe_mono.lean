-- Prove2me | solution 1 for GlobalTheory.ThetaFacW.CoinvLe.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:50.937483+00:00
-- url     : https://prove2.me/submissions/ef4e57f8-1eb6-4d1c-9e0a-decaee171ed1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacW
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaFac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThetaFacW
namespace CoinvLe
theorem _root_.solution {B : Base F E} {om : Rep σ Y W} {D N N' : Submodule ℂ (Fn F n d)} (h : CoinvLe B om D N)
    (hN : N ≤ N') : CoinvLe B om D N' :=
  ⟨fun v g hg Φ hΦ => hN (h.fin v g hg Φ hΦ), fun γ hγ Φ hΦ Φ₁ hΦ₁ hd => hN (h.lie γ hγ Φ hΦ Φ₁ hΦ₁ hd),
    fun k hk Φ hΦ => hN (h.cpt k hk Φ hΦ)⟩
end CoinvLe
end GlobalTheory.ThetaFacW
