-- Prove2me | solution 1 for Formalism.L2.Col.Deco.stab0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:55:15.872772+00:00
-- url     : https://prove2.me/submissions/69674238-3632-4ec6-afea-864cc42cf418

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_43.hex_bf.Thm_Formalism_L2_Col_unipMod_of_frame
import Theorems.hex_5c.hex_38.Thm_Formalism_L2_Col_isometry_unipotent_mod_eq_one
import Theorems.hex_97.hex_75.Thm_Formalism_L2_Col_Deco_Ok_isFrameMod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_21.hex_ac.Thm_Formalism_L2_Col_hStd_isSymm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco
theorem _root_.solution (hpos : ∀ x : Sp E n, x ≠ 0 → 0 < Algebra.trace ℚ E (hStd E n x x))
    {d : Deco E n ST SG} (hd : d.Ok) {ga : Sp E n ≃ₗ[E] Sp E n} (hga : ga ∈ UF E n)
    {h : GLG E n SG} (hN : (d.act ga h).N = d.N) (hbe : (d.act ga h).be = d.be)
    (w : SG) {g : ℕ} (hg : g.Prime) (hgw : (g : 𝓞 E) ∈ w.1.asIdeal)
    (hbig : finrank ℚ E * n + 1 < g)
    (hu : IsNilpotent (((h w : GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)) :
      Matrix (Fin n) (Fin n) (𝓞 E ⧸ w.1.asIdeal)) - 1)) : ga = 1 ∧ h = 1 := by
  have hb : ∀ (w' : SG) (y : Sp E n), d.be w' (ga y) = (h w').1.mulVec (d.be w' y) := by
    intro w' y
    have := congrFun (congrFun hbe w') (ga y)
    simp only [Deco.act, LinearEquiv.symm_apply_apply] at this
    exact this.symm
  have h1 : ga = 1 := by
    refine isometry_unipotent_mod_eq_one (hStd E n) hStd_isSymm hpos hd.lat
      (w := w.1.asIdeal) w.1.isPrime.ne_top hg hgw (by rwa [Module.finrank_fin_fun]) hga ?_
    exact unipMod_of_frame (hd.isFrameMod w) hN hu (fun y _ => hb w y)
  refine ⟨h1, ?_⟩
  funext w'
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨x, -, rfl⟩ := hd.be_surj w' v
  have := hb w' x
  rw [h1] at this
  simpa using this.symm
end Deco
end Formalism.L2.Col
