-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.dnN_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:05:40.442896+00:00
-- url     : https://prove2.me/submissions/7557140f-c3f1-4f6c-867e-d2043b08ed00

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_99.hex_d0.Thm_Formalism_L2_Col_unimodular_eq_of_le
import Theorems.hex_c2.hex_ce.Thm_Formalism_L2_Col_Deco_up_f_of_mem
import Theorems.hex_5f.hex_27.Thm_Formalism_L2_Col_inv_integral
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_6e.hex_1c.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_span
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
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {x : Sp E n} (hx : x ∈ d.N)
    (hfx : d.f P x = 1) : (d.up P q x).dnN P = d.N := by
  have hd' := hd.up P hP hq hq2 hx hfx
  obtain ⟨-, -, -, h4, h5⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx
  refine unimodular_eq_of_le (hd'.dnN_spec P hP.ne).2.1 hd.uni (sup_le ?_ ?_)
  · intro y hy
    obtain ⟨hy1, hy2⟩ := (hd'.mem_kerAt P y).1 hy
    replace hy1 : y ∈ upN P.1.asIdeal d.N x := hy1
    rw [d.up_f_of_mem P q x hy1] at hy2
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (h4 hy1)
    obtain ⟨b, hb, rfl⟩ := neighbourConstruct_mem_span.1 hv
    obtain ⟨β, hβ⟩ := neighbourConstruct_mem_inv.1 hb q hq
    have e1 : q • (b • x) = β • x := by
      rw [← algebraMap_smul E q (b • x), smul_smul, ← hβ, algebraMap_smul]
    rw [smul_add, e1, hd.f_add P _ (le_locP _ _ (d.N.smul_mem q hu)) _
      (le_locP _ _ (d.N.smul_mem β hx)), hd.f_smul P q u (le_locP _ _ hu),
      hd.f_smul P β x (le_locP _ _ hx), hfx, Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul,
      zero_add, mul_one] at hy2
    obtain ⟨r, hr⟩ := inv_integral P.1 hq hq2 hb (Ideal.Quotient.eq_zero_iff_mem.1 hy2) hβ.symm
    rw [← hr, algebraMap_smul]
    exact Submodule.add_mem _ hu (Submodule.smul_mem _ r hx)
  · have hIN : (conjPrime₂ P.1).asIdeal • d.N ≤ (d.up P q x).kerAt P := by
      rw [Submodule.smul_le]
      intro r hr y hy
      have h1 : r • y ∈ upN P.1.asIdeal d.N x :=
        h5 (Submodule.smul_mem_smul hr ((le_sup_left : d.N ≤ upA P.1.asIdeal d.N x) hy))
      rw [hd'.mem_kerAt]
      refine ⟨h1, ?_⟩
      rw [d.up_f_of_mem P q x h1, hd.f_smul P q _ (le_locP _ _ (d.N.smul_mem r hy)),
        Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul]
    rw [Submodule.smul_le]
    intro p hp u hu
    exact conj_smul_dual_mem hd.uni hIN (by rw [mem_conjP, cO_cO]; exact hp) hu
end Deco.Ok
end Formalism.L2.Col
