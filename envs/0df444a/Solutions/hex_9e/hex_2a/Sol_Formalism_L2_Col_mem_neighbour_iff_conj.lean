-- Prove2me | solution 1 for Formalism.L2.Col.mem_neighbour_iff_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:23:34.807384+00:00
-- url     : https://prove2.me/submissions/bb0584cf-3c01-4638-9f22-6e60ab364aec

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Theorems.hex_6e.hex_dd.Thm_Formalism_L2_Col_DecoSet_mem_heckeNb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_11.hex_b0.Thm_Formalism_L2_Col_conjIdeal_ne_bot
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime
import Theorems.hex_19.hex_e9.Thm_Formalism_L2_Col_wmp_isHeckeNbr_symm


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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution (c : DecoPts S E n ST SG) (P : HeightOneSpectrum (𝓞 E)) (i : ℕ) (d d' : S.D) :
    d ∈ c.nb P.asIdeal i d' ↔ d' ∈ c.nb (conjPrime₂ P).asIdeal i d := by
  rw [c.mem_nb, c.mem_nb, DecoSet.mem_heckeNb P.ne_bot (conjIdeal_ne_bot P.ne_bot),
    DecoSet.mem_heckeNb (conjPrime₂ P).ne_bot (conjIdeal_ne_bot (conjPrime₂ P).ne_bot)]
  constructor
  · rintro ⟨hn, hf, hb⟩
    exact ⟨wmp_isHeckeNbr_symm (c.pts d').2.lat (c.pts d).2.lat (c.pts d').2.uni (c.pts d).2.uni hn, hf.symm, hb.symm⟩
  · rintro ⟨hn, hf, hb⟩
    have h' := wmp_isHeckeNbr_symm (c.pts d).2.lat (c.pts d').2.lat (c.pts d).2.uni (c.pts d').2.uni hn
    rw [conjugatePrime_conjugatePrime] at h'
    exact ⟨h', hf.symm, hb.symm⟩
end Formalism.L2.Col
