-- Prove2me | solution 1 for Formalism.L2.Col.Sc.Fr.tfa_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:21.969054+00:00
-- url     : https://prove2.me/submissions/4747631d-afb8-4f95-bcd2-8a0c1933aed8

import Definitions.hex_6d.hex_7e.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAlt
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
import Theorems.hex_af.hex_55.Thm_Formalism_L2_Col_Deco_Ok_hasLift
import Theorems.hex_af.hex_1d.Thm_Formalism_L2_Col_Deco_liftFr_spec
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open Formalism Formalism.L2 Formalism.L2.Col Formalism.L2.Col.Sc Formalism.L2.Col.Sc.Fr
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.Sc.Fr
theorem _root_.solution {SG : Finset (HeightOneSpectrum (𝓞 E))} {ST : Finset (HeightOneSpectrum (𝓞 E))} {N n : ℕ} (hN : N = n + 1) (pi : 𝓞 E)
    (d : DecoSet E n ∅ SG) (hOk : (d.1.til (ST := ST) pi).Ok) (w : SG) (x : Sp E N) :
    tfaExt hN (d.1.liftFr w) x ∈ localization₂ w.1.asIdeal (DecoSet.tilH (ST := ST) hN pi d).1.N ↔ x ∈ stdAt E N w.1 := by
  subst hN
  have hl := Deco.liftFr_spec (d.2.hasLift w)
  show extE (d.1.liftFr w) x ∈ localization₂ w.1.asIdeal (DecoSet.til (ST := ST) pi d).1.N ↔ _
  unfold DecoSet.til
  rw [dif_pos hOk]
  show extE (d.1.liftFr w) x ∈ localization₂ w.1.asIdeal (tilN d.1.N) ↔ _
  rw [mem_localization_tilN, initL_extE, extE_last, tfa_std_iff]
  exact and_congr_left' (hl.1 _)
end Formalism.L2.Col.Sc.Fr
