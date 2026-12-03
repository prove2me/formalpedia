-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.up_f_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:19.589447+00:00
-- url     : https://prove2.me/submissions/a579117d-78f0-4412-b94f-c3fe08f01e69

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d4.hex_17.Thm_Formalism_L2_Col_Deco_up_f
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
    (hfx : d.f P x = 1) : (d.up P q x).f P ((algebraMap (𝓞 E) E q)⁻¹ • x) = 1 := by
  obtain ⟨-, -, -, -, h5⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx
  obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 hq hq2
  obtain ⟨e, he, e', he', hee⟩ := exists_coprime hP.ne
  have heP : e ∉ P.1.asIdeal := by
    intro h'
    apply one_notMem P.1
    rw [← hee]
    exact Ideal.add_mem _ h' he'
  have hq0 : algebraMap (𝓞 E) E q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at har
    apply hr
    rw [(FaithfulSMul.algebraMap_eq_zero_iff (𝓞 E) E).1 har.symm]
    exact Ideal.zero_mem _
  have hmem : (algebraMap (𝓞 E) E q)⁻¹ • x ∈ localization₂ P.1.asIdeal (upN P.1.asIdeal d.N x) := by
    refine (mem_locP _ _ _).2 ⟨e * r, fun hm => (P.1.isPrime.mem_or_mem hm).elim heP hr, ?_⟩
    have : (e * r) • ((algebraMap (𝓞 E) E q)⁻¹ • x) = e • (a • x) := by
      rw [mul_smul, ← algebraMap_smul E r, smul_smul, ← har, mul_comm (algebraMap (𝓞 E) E q) a,
        mul_assoc, mul_inv_cancel₀ hq0, mul_one]
    rw [this]
    exact h5 (Submodule.smul_mem_smul he ((le_sup_right : _ ≤ upA P.1.asIdeal d.N x)
      (Submodule.subset_span ⟨a, ha, rfl⟩)))
  rw [Deco.up_f, if_pos hmem, ← algebraMap_smul E q, smul_smul, mul_inv_cancel₀ hq0, one_smul, hfx]
end Deco.Ok
end Formalism.L2.Col
