-- Prove2me | solution 1 for Formalism.L2.Col.cols_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:12:37.04461+00:00
-- url     : https://prove2.me/submissions/dfbd9095-beb1-4f4b-b372-6e3ca459f72d

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Theorems.hex_f8.hex_c6.Thm_Formalism_L2_Col_DOp_ne_zero
import Theorems.hex_8a.hex_2a.Thm_Formalism_L2_Col_DecoSet_finite_reps
import Theorems.hex_a7.hex_57.Thm_Formalism_L2_Col_DecoSet_finite_stabilizer
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_Col_MfL_isLattice
import Theorems.hex_ce.hex_5c.Thm_Formalism_L2_Col_MfL_ne_bot
import Theorems.hex_85.hex_1d.Thm_Formalism_L2_Col_MramH_good
import Theorems.hex_fd.hex_52.Thm_Formalism_L2_Col_MramL_isLattice
import Theorems.hex_86.hex_51.Thm_Formalism_L2_Col_MramL_ne_bot
import Theorems.hex_de.hex_29.Thm_Formalism_L2_Col_Mu0H_good
import Theorems.hex_df.hex_85.Thm_Formalism_L2_Col_NmOp_ne_zero
import Theorems.hex_2d.hex_29.Thm_Formalism_L2_Col_UOp_ne_zero
import Theorems.hex_a8.hex_7a.Thm_Formalism_L2_Col_card_divs_of_norm
import Theorems.hex_03.hex_09.Thm_Formalism_L2_Col_colVal_del_ne_bot
import Theorems.hex_54.hex_1b.Thm_Formalism_L2_Col_colVal_del_smul
import Theorems.hex_07.hex_70.Thm_Formalism_L2_Col_colVal_isLattice
import Theorems.hex_2b.hex_b1.Thm_Formalism_L2_Col_colVal_nab_smul
import Theorems.hex_e1.hex_41.Thm_Formalism_L2_Col_col_ipAt_pos
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_Col_conj_norm
import Theorems.hex_7c.hex_03.Thm_Formalism_L2_Col_finrank_MramV_lt
import Theorems.hex_eb.hex_40.Thm_Formalism_L2_Col_finrank_MramV_pos_ok
import Theorems.hex_21.hex_c3.Thm_Formalism_L2_Col_gauss_Kq
import Theorems.hex_5a.hex_a4.Thm_Formalism_L2_Col_gauss_f
import Theorems.hex_69.hex_48.Thm_Formalism_L2_Col_gauss_rank
import Theorems.hex_13.hex_a6.Thm_Formalism_L2_Col_gz_cop
import Theorems.hex_e0.hex_1e.Thm_Formalism_L2_Col_gz_norm
import Theorems.hex_f9.hex_44.Thm_Formalism_L2_Col_ndCh_ok
import Theorems.hex_e4.hex_24.Thm_Formalism_L2_Col_ndPs_ok
import Theorems.hex_0e.hex_40.Thm_Formalism_L2_Col_ndW_ok
import Theorems.hex_9d.hex_22.Thm_Formalism_L2_Col_ndX_ok
import Theorems.hex_cb.hex_c9.Thm_Formalism_L2_Col_nd_big
import Theorems.hex_94.hex_53.Thm_Formalism_L2_Col_nd_exists_VV
import Theorems.hex_5b.hex_5e.Thm_Formalism_L2_Col_nd_free
import Theorems.hex_46.hex_84.Thm_Formalism_L2_Col_nd_sizes
import Theorems.hex_83.hex_e4.Thm_Formalism_L2_Col_norm_divs_of_norm
import Theorems.hex_05.hex_42.Thm_Formalism_L2_Col_posStar_of_conj
import Theorems.hex_00.hex_df.Thm_Formalism_L2_Col_roundPk_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end Cols
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Form
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Form
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Form
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Form
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Roots
variable {K : Type} [Field K] [NumberField K]
end Roots
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Roots
variable {K : Type} [Field K] [NumberField K]
end Roots
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Form
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Form
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
end Cols
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section Cert
end Cert
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
section GaussInst
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
end GaussInst
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
end Formalism.L2.Col
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
theorem solution : ∃ (X : Fields) (Pr : Primes X) (Ch : Chars X Pr Examples₂.R0.m) (Ps : CharT X Pr)
    (W : Wts X Pr.Word Examples₂.R0) (hX : X.Ok) (a : ℝ),
    Pr.Ok ∧ Ch.Ok ∧ Ps.Ok ∧ W.Ok ∧ Sizes Pr W a ∧ W.tops.Nonempty ∧ Nonempty Pr.Word ∧
      ∀ u : Pr.Word,
        (colGSD W Ch u 0).Free ∧ (colGSD W Ch u 0).FreeOnCl (DiaG X.E (Pr.vT u)) ∧
        0 < finrank X.K (MramV W Ch u) ∧ finrank X.K (MramV W Ch u) < finrank X.K (MfV W Ch u) ∧
        (∀ P, NmOp W Ch u 0 P ≠ 0 ∧ UOp W Ch u 0 P ≠ 0 ∧ DOp W Ch u 0 P ≠ 0) ∧
        (∃ w : HeightOneSpectrum (𝓞 X.K), seenC Pr u w ∧ (VVTc W u w).Nonempty) ∧
        Submodule.IsLattice X.K (MfL W Ch u) ∧ Submodule.IsLattice X.K (MramL W Ch u) ∧
        MfL W Ch u ≠ ⊥ ∧ MramL W Ch u ≠ ⊥ ∧ (Mu0H W Ch hX u).Good ∧ (MramH W Ch hX u).Good ∧
        (∀ j d, Submodule.IsLattice X.K ((colGSD W Ch u j).Del d) ∧ (colGSD W Ch u j).Del d ≠ ⊥) ∧
        ∀ (j : ℕ) (v : InfinitePlace X.K) (φ : ColV W Ch u j), φ ≠ 0 →
          0 < (colGSD W Ch u j).ipAt (colOk W Ch hX u j) v φ φ := by
  refine ⟨ndX, ndPr, ndCh, ndPs, ndW, ndX_ok, 100, ndPr_ok, ndCh_ok, ndPs_ok, ndW_ok, nd_sizes, ⟨(), Finset.mem_univ _⟩, ⟨()⟩,
    fun u => ⟨(nd_free u).1, (nd_free u).2, finrank_MramV_pos_ok ndW ndCh ndX_ok ndPr_ok nd_big u,
      finrank_MramV_lt ndW ndCh ndX_ok ndPr_ok nd_big u,
      fun P => ⟨NmOp_ne_zero ndW ndCh ndX_ok ndPr_ok nd_big u P, UOp_ne_zero ndW ndCh ndX_ok ndPr_ok nd_big u P,
        DOp_ne_zero ndW ndCh ndX_ok ndPr_ok nd_big u P⟩,
      nd_exists_VV u,
      MfL_isLattice ndW ndCh ndX_ok u, MramL_isLattice ndW ndCh ndX_ok u,
      MfL_ne_bot ndW ndCh ndX_ok ndPr_ok nd_big u, MramL_ne_bot ndW ndCh ndX_ok ndPr_ok nd_big u,
      Mu0H_good ndW ndCh ndX_ok u, MramH_good ndW ndCh ndX_ok u,
      fun j d => ⟨(colVal_isLattice ndW ndCh u j d).2, colVal_del_ne_bot ndW ndCh u j d⟩,
      fun j v φ hφ => col_ipAt_pos ndW ndCh ndX_ok u j v hφ⟩⟩
