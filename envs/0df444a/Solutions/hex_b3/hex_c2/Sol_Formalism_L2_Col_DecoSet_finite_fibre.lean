-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.finite_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:19.499962+00:00
-- url     : https://prove2.me/submissions/f649eeec-ba11-4f51-b9e6-a588a8850e9f

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_eb.hex_a5.Thm_Formalism_L2_Col_Deco_Ok_f_eq_of_span
import Theorems.hex_da.hex_19.Thm_Formalism_L2_Col_Deco_Ok_be_eq_of_span
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
namespace DecoSet
theorem _root_.solution (N : Submodule (𝓞 E) (Sp E n)) (hN : N.FG) :
    {d : DecoSet E n ST SG | d.1.N = N}.Finite := by
  obtain ⟨S, hS⟩ := hN
  let Φ : {d : DecoSet E n ST SG | d.1.N = N} →
      (∀ P : ST, S → 𝓞 E ⧸ P.1.asIdeal) × (∀ w : SG, S → Fin n → 𝓞 E ⧸ w.1.asIdeal) :=
    fun d => (fun P b => d.1.1.f P b.1, fun w b => d.1.1.be w b.1)
  have hΦ : Function.Injective Φ := by
    rintro ⟨d, hd⟩ ⟨d', hd'⟩ hdd
    have hd0 : d.1.N = N := hd
    have hd0' : d'.1.N = N := hd'
    apply Subtype.ext
    apply Subtype.ext
    have e1 := congrArg Prod.fst hdd
    have e2 := congrArg Prod.snd hdd
    refine Deco.Ok.ext_on d.2 d'.2 (hd0.trans hd0'.symm) (fun P => ?_) (fun w => ?_)
    · exact Deco.Ok.f_eq_of_span d.2 d'.2 (hd0.trans hd0'.symm) (hS.trans hd0.symm) P
        fun b hb => congrFun (congrFun e1 P) ⟨b, hb⟩
    · exact Deco.Ok.be_eq_of_span d.2 d'.2 (hd0.trans hd0'.symm) (hS.trans hd0.symm) w
        fun b hb => congrFun (congrFun e2 w) ⟨b, hb⟩
  exact Set.finite_coe_iff.1 (Finite.of_injective Φ hΦ)
end DecoSet
end Formalism.L2.Col
