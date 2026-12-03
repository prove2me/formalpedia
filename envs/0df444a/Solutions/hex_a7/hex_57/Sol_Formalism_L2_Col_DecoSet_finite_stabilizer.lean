-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.finite_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:48.816911+00:00
-- url     : https://prove2.me/submissions/3c63eaaf-1dff-4a29-b094-459fd4d610ff

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_0a.hex_aa.Thm_Formalism_L2_Col_hStd_pos
import Theorems.hex_7d.hex_9c.Thm_Formalism_L2_Col_DecoSet_stab_fst_injective
import Theorems.hex_6c.hex_65.Thm_Formalism_HermitianLatticesTheory_final_autFinite
import Theorems.hex_21.hex_ac.Thm_Formalism_L2_Col_hStd_isSymm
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
theorem _root_.solution (hE : PosStar E) (d : DecoSet E n ST SG) :
    Finite (MulAction.stabilizer (UF E n × GLG E n SG) d) := by
  have hA := final_autFinite E (Sp E n) (hStd E n) hStd_isSymm (hStd_pos hE) d.1.N d.2.lat
  have : Finite {g : Sp E n ≃ₗ[E] Sp E n | g ∈ isom (hStd E n) ∧ gmap g d.1.N = d.1.N} := hA
  let Φ : MulAction.stabilizer (UF E n × GLG E n SG) d →
      {g : Sp E n ≃ₗ[E] Sp E n | g ∈ isom (hStd E n) ∧ gmap g d.1.N = d.1.N} :=
    fun a => ⟨a.1.1.1, a.1.1.2, congrArg (fun d : DecoSet E n ST SG => d.1.N) a.2⟩
  refine Finite.of_injective Φ ?_
  intro a b hab
  apply Subtype.ext
  exact DecoSet.stab_fst_injective d a.2 b.2 (Subtype.ext (show a.1.1.1 = b.1.1.1 from
    congrArg (fun g : {g : Sp E n ≃ₗ[E] Sp E n | g ∈ isom (hStd E n) ∧ gmap g d.1.N = d.1.N} => g.1) hab))
end DecoSet
end Formalism.L2.Col
