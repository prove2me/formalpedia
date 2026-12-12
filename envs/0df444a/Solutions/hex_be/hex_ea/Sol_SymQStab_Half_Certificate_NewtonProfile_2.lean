-- Prove2me | solution 1 for SymQStab.Half.Certificate.NewtonProfile_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:22:29.56533+00:00
-- url     : https://prove2.me/submissions/fb50516a-c84a-4226-91aa-4baec02a23ea


/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Theorems.hex_29.hex_cc.Thm_SymQStab_Half_Certificate_NewtonProfile_1
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

private theorem B_mul_ok_rad : ∀ {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512), (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem B_sq_ok_rad : ∀ {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K), (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem B_sub_ok_rad : ∀ {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024), (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem abs_le_abs_sub_add : ∀ (m x : ℝ), |m| ≤ |x - m| + |x| := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.1

private theorem abs_one_sub_le : ∀ (x : ℝ), |1 - x| ≤ 1 + |x| := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem nat_shl_eq : ∀ (x n : ℕ), Nat.shiftLeft x n = x * 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.1

private theorem nonneg_of_zero_le : ∀ {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf), B.nonneg x = true := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem erf_rat_bound_all (m1 : ℕ) (hm : 1 ≤ m1) :
    (2 * m1 - 1) * 3 ≤ 1 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 1 := ⟨m1 - 1, by omega⟩
  have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hsub]
  rcases j with _ | j
  · norm_num
  · nlinarith

private theorem erf_rat_bound_ge3 (m1 : ℕ) (hm : 3 ≤ m1) :
    (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 3 := ⟨m1 - 3, by omega⟩
  have hsub : 2 * (j + 3) - 1 = 2 * j + 5 := by omega
  rw [hsub]; nlinarith

theorem abs_expTail_le {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    ∀ k m : ℕ, |expTail u k m| ≤ 80 := by
  have hge4 : ∀ m k : ℕ, 4 ≤ k → |expTail u k m| ≤ 5 := by
    intro m
    induction m with
    | zero => intro k _; rw [expTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← expTail_step]
      have hk1 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk1
      have hprod : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
        have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 * (1 / 5) :=
          mul_le_mul hu4 hinv (by positivity) (by norm_num)
        have h2 := ih (k + 1) (by omega)
        nlinarith [abs_nonneg (expTail u (k + 1) m)]
      linarith [abs_one_sub_le (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)]
  have hk3 : ∀ m : ℕ, |expTail u 3 m| ≤ 6 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hge4 m 4 (by omega)
      have htri := abs_one_sub_le (u * ((3 : ℕ) + 1 : ℝ)⁻¹ * expTail u 4 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((3 : ℕ) : ℝ) + 1)⁻¹| = 1 / 4 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 4 m)]
  have hk2 : ∀ m : ℕ, |expTail u 2 m| ≤ 9 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk3 m
      have htri := abs_one_sub_le (u * ((2 : ℕ) + 1 : ℝ)⁻¹ * expTail u 3 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((2 : ℕ) : ℝ) + 1)⁻¹| = 1 / 3 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 3 m)]
  have hk1 : ∀ m : ℕ, |expTail u 1 m| ≤ 19 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk2 m
      have htri := abs_one_sub_le (u * ((1 : ℕ) + 1 : ℝ)⁻¹ * expTail u 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((1 : ℕ) : ℝ) + 1)⁻¹| = 1 / 2 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 2 m)]
  have hk0 : ∀ m : ℕ, |expTail u 0 m| ≤ 77 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk1 m
      have htri := abs_one_sub_le (u * ((0 : ℕ) + 1 : ℝ)⁻¹ * expTail u 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((0 : ℕ) : ℝ) + 1)⁻¹| = 1 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 1 m)]
  intro k m
  by_cases h4 : 4 ≤ k
  · exact (hge4 m k h4).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)
    · exact (hk2 m).trans (by norm_num)
    · exact (hk3 m).trans (by norm_num)

theorem abs_erfTail_le {w : ℝ} (hw0 : 0 ≤ w) (hw4 : w ≤ 4) :
    ∀ k m : ℕ, |erfTail w k m| ≤ 40 := by
  have hge2 : ∀ m k : ℕ, 2 ≤ k → |erfTail w k m| ≤ 21 := by
    intro m
    induction m with
    | zero => intro k _; rw [erfTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← erfTail_step]
      set m1 := k + 1
      have hrat : ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) ≤ 5 / 21 := by
        have hpos : (0 : ℝ) < (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 m1 (by omega)
      have hrat_nn : 0 ≤ ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
      have h2 := ih (k + 1) (by omega)
      have hprod : |w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k + 1) m| ≤ 20 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
        have h1 : w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) ≤ 4 * (5 / 21) :=
          mul_le_mul hw4 hrat hrat_nn (by norm_num)
        nlinarith [abs_nonneg (erfTail w (k + 1) m)]
      linarith [abs_one_sub_le (w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k + 1) m)]
  have hk1 : ∀ m : ℕ, |erfTail w 1 m| ≤ 27 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hge2 m 2 (by omega)
      have htri := abs_one_sub_le
        (w * (((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ)) * erfTail w 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ))| = 3 / 10 := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 2 m)]
  have hk0 : ∀ m : ℕ, |erfTail w 0 m| ≤ 37 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hk1 m
      have htri := abs_one_sub_le
        (w * (((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ)) * erfTail w 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ))| = 1 / 3 := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 1 m)]
  intro k m
  by_cases h2 : 2 ≤ k
  · exact (hge2 m k h2).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)

private theorem invIntB_ok_rad {k : ℕ} (hk : k < 31) :
    (invIntB k).ok = true ∧ (invIntB k).R = 3 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

private theorem erfRatioB_ok_rad {k : ℕ} (hk : k < 31) :
    (erfRatioB k).ok = true ∧ (erfRatioB k).R = 1 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

theorem expNeg32_ok_rad {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30) :
    (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96 := by
  have hu_in := (Bin_iff_Icc uB u).mp (hu hok)
  have hu0 : 0 ≤ u := hlb.trans hu_in.1
  have hu4 : u ≤ 4 := hu_in.2.trans hub
  have huB_rad_nn : 0 ≤ uB.rad := by unfold B.rad; positivity
  have huB_abs : |uB.mid| + uB.rad ≤ 5 := by
    have hlb' := hlb; have hub' := hub
    unfold B.lbOf at hlb'; unfold B.ubOf at hub'
    rw [abs_of_nonneg (by linarith)]; linarith
  let eps : ℝ := 5 * uB.rad + 20 / 2 ^ 96
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have heps_le : eps ≤ 1 / 2 ^ 26 := by dsimp only [eps]; norm_num at hrad ⊢; linarith
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (expTail u k m) →
      accB.rad ≤ (5 : ℝ) ^ (4 - min k 4) * (m : ℝ) * (100 * eps) →
      (expNegHorner uB k accB).ok = true ∧
      (expNegHorner uB k accB).rad ≤ 625 * 31 * (100 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [expNegHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (5 : ℝ) ^ (4 - min (k + 1) 4) ≤ 625 := by
          have : 4 - min (k + 1) 4 ≤ 4 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 625 * 31 * (100 * eps) := by
          calc accB.rad ≤ (5 : ℝ) ^ (4 - min (k + 1) 4) * (m : ℝ) * (100 * eps) := ha_rad
            _ ≤ 625 * 31 * (100 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        norm_num at heps_le ⊢; linarith
      rw [expNegHorner_succ]
      obtain ⟨hi_ok, hi_R⟩ := invIntB_ok_rad hk31
      have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_mem : Bmem (invIntB k) (((k : ℝ) + 1)⁻¹) := by
        rw [invIntB_eq]
        have hcast : ((Int.ofNat (k + 1) : Int) : ℝ) = (k : ℝ) + 1 := by
          change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1; push_cast; ring
        rw [← hcast]; exact Bmem_inv (Bmem_ofInt (Int.ofNat (k + 1)))
      have hinv_in : |((k : ℝ) + 1)⁻¹ - (invIntB k).mid| ≤ 3 / 2 ^ 96 := by
        have := hinv_mem hi_ok; unfold Bin B.rad at this; rwa [hi_R, Nat.cast_ofNat] at this
      have hinv_abs : |(invIntB k).mid| + (invIntB k).rad ≤ 2 := by
        have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        have htri := abs_le_abs_sub_add (invIntB k).mid (((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg h1] at htri
        have h396 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad huB_abs hinv_abs (by norm_num) (by norm_num)
      rw [hok, hi_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul uB (invIntB k)) (u * ((k : ℝ) + 1)⁻¹) := Bmem_mul hu hinv_mem
      have hp1_rad_eps : (B.mul uB (invIntB k)).rad ≤ eps := by
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        dsimp only [eps]; rw [hr] at hp1_rad; linarith
      let A : ℝ := if 4 ≤ k then 1 else 5
      have hA_bound : |(B.mul uB (invIntB k)).mid| + (B.mul uB (invIntB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul uB (invIntB k)).mid (u * ((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg (mul_nonneg hu0 (by positivity))] at htri
        have heps_10 : eps ≤ 1 / 20 := le_trans heps_le (by norm_num)
        dsimp only [A]; split_ifs with hk4
        · have hk5 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk4
          have hinv5 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk5
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 / 5 := by
            have := mul_le_mul hu4 hinv5 (by positivity) (by norm_num); linarith
          linarith
        · have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          linarith
      have hacc_val := abs_expTail_le hu0 hu4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 82 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (expTail u (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by dsimp only [A]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul uB (invIntB k)) accB)
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul uB (invIntB k)) accB).rad ≤ A * accB.rad + 100 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 8 * eps := by dsimp only [eps]; linarith [huB_rad_nn]
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 82)]
      have hp2_mid_le : |(B.mul (B.mul uB (invIntB k)) accB).mid| ≤ 400 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul uB (invIntB k)) accB).mid
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)
        have hval : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 320 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
          have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          nlinarith [abs_nonneg (expTail u (k + 1) m)]
        have hA5 : A ≤ 5 := by dsimp only [A]; split_ifs <;> norm_num
        have heps_small : 100 * eps ≤ 1 := by
          have : eps ≤ 1 / 100 := le_trans heps_le (by norm_num)
          linarith
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul uB (invIntB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)) (expTail u k (m + 1)) := by
        rw [← expTail_step]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)).rad ≤
          (5 : ℝ) ^ (4 - min k 4) * ((m + 1 : ℕ) : ℝ) * (100 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk4 : 4 ≤ k
        · have hm1 : 4 - min (k + 1) 4 = 0 := by omega
          have hm2 : 4 - min k 4 = 0 := by omega
          have hA1 : A = 1 := if_pos hk4
          rw [hm1, pow_zero, one_mul] at ha_rad
          rw [hm2, pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA5 : A = 5 := if_neg hk4
          rw [hA5] at hp2_rad_le
          interval_cases k
          · have c1 : (5 : ℝ) ^ (4 - min (0 + 1) 4) = 125 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (1 + 1) 4) = 25 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 1 4) = 125 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (2 + 1) 4) = 5 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 2 4) = 25 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (3 + 1) 4) = 1 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 3 4) = 5 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (expTail u 31 0) := by rw [expTail_zero_right]; exact Bmem_one
  obtain ⟨hp_ok, hp_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hnn_ok : B.nonneg uB = true := nonneg_of_zero_le hok hlb
  have hle4_ok : B.le uB B.four = true :=
    le_true_of_ubOf_le_lbOf hok B.four_exact.1 (hub.trans_eq B.four_exact.2.1.symm)
  unfold expNeg32; dsimp only []
  refine ⟨by rw [hnn_ok, hle4_ok, hp_ok]; rfl, ?_⟩
  unfold B.rad at hp_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  dsimp only [eps] at hp_rad
  unfold B.rad at hp_rad
  have h24 : (625 : ℝ) * 31 * (100 * (5 * ((uB.R : ℝ) / 2 ^ 96) + 20 / 2 ^ 96)) ≤
      2 ^ 24 * ((uB.R : ℝ) / 2 ^ 96) + 2 ^ 30 / 2 ^ 96 := by
    have hc1 : (625 : ℝ) * 31 * 500 ≤ 2 ^ 24 := by norm_num
    have hc2 : (625 : ℝ) * 31 * 2000 ≤ 2 ^ 30 := by norm_num
    have hR_nn : 0 ≤ (uB.R : ℝ) / 2 ^ 96 := by positivity
    nlinarith
  linarith

theorem erfInt32_ok_rad {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100) :
    (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51 := by
  have he_rad : eB.rad = 0 := by unfold B.rad; rw [hR]; simp
  have he_mem : Bmem eB eB.mid := Bmem_mid_of_rad_zero
  have hneq0 : B.exactEq eB B.zero = false := by
    cases heq : B.exactEq eB B.zero
    · rfl
    · exfalso; have := B.exactEq_sound heq he_mem Bmem_zero; linarith
  have hnn_ok : B.nonneg eB = true :=
    nonneg_of_zero_le hok (by unfold B.lbOf; rw [he_rad]; linarith)
  have hle2_ok : B.le eB B.two = true :=
    le_true_of_ubOf_le_lbOf hok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, he_rad]; linarith)
  obtain ⟨hw_ok, hw_rad⟩ := B_sq_ok_rad (a := eB) (K := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith)
  rw [hok] at hw_ok; rw [he_rad, mul_zero, zero_add] at hw_rad
  generalize hwB_def : B.sq eB = wB at hw_ok hw_rad
  generalize hw_def : eB.mid ^ 2 = w
  have hw0 : 0 ≤ w := by rw [← hw_def]; exact sq_nonneg _
  have hw4 : w ≤ 4 := by rw [← hw_def]; nlinarith
  have hw_mem : Bmem wB w := by rw [← hwB_def, ← hw_def]; exact Bmem_sq he_mem
  clear hw_def
  have hw_abs : |wB.mid| + wB.rad ≤ 5 := by
    have hin := hw_mem hw_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add wB.mid w
    rw [abs_of_nonneg hw0] at htri
    have h296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  generalize heps_def : ((20 : ℝ) / 2 ^ 96) = eps
  have heps_val : eps = 20 / 2 ^ 96 := heps_def.symm
  clear heps_def
  have heps_nn : 0 ≤ eps := by rw [heps_val]; positivity
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (erfTail w k m) →
      accB.rad ≤ (2 : ℝ) ^ (2 - min k 2) * (m : ℝ) * (60 * eps) →
      (erfIntHorner wB k accB).ok = true ∧
      (erfIntHorner wB k accB).rad ≤ 4 * 31 * (60 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [erfIntHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (2 : ℝ) ^ (2 - min (k + 1) 2) ≤ 4 := by
          have : 2 - min (k + 1) 2 ≤ 2 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 4 * 31 * (60 * eps) := by
          calc accB.rad ≤ (2 : ℝ) ^ (2 - min (k + 1) 2) * (m : ℝ) * (60 * eps) := ha_rad
            _ ≤ 4 * 31 * (60 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        have he1 : 4 * 31 * (60 * eps) ≤ 1 := by rw [heps_val]; norm_num
        exact h1.trans he1
      rw [erfIntHorner_succ]
      obtain ⟨hr_ok, hr_R⟩ := erfRatioB_ok_rad hk31
      generalize hrat_def :
        ((2 * (k + 1) - 1 : ℕ) : ℝ) / (((2 * (k + 1) + 1) * (k + 1) : ℕ) : ℝ) = rat
      have hrat_mem : Bmem (erfRatioB k) rat := by
        rw [← hrat_def, erfRatioB_eq]
        simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using
          Bmem_ofRat (Int.ofNat (2 * (k + 1) - 1)) ((2 * (k + 1) + 1) * (k + 1))
      have hrat_nn : 0 ≤ rat := by rw [← hrat_def]; positivity
      have hrat_le1 : rat ≤ 1 / 3 := by
        rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_all (k + 1) (by omega)
      have hrat_in : |rat - (erfRatioB k).mid| ≤ 1 / 2 ^ 96 := by
        have := hrat_mem hr_ok; unfold Bin B.rad at this; rwa [hr_R, Nat.cast_one] at this
      have hrat_abs : |(erfRatioB k).mid| + (erfRatioB k).rad ≤ 1 := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        have htri := abs_le_abs_sub_add (erfRatioB k).mid rat
        rw [abs_of_nonneg hrat_nn] at htri
        have h196 : (1 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad hw_abs hrat_abs (by norm_num) (by norm_num)
      rw [hw_ok, hr_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul wB (erfRatioB k)) (w * rat) := Bmem_mul hw_mem hrat_mem
      have hp1_rad_eps : (B.mul wB (erfRatioB k)).rad ≤ eps := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        rw [heps_val]; rw [hr] at hp1_rad; linarith
      generalize hA_def : (if 2 ≤ k then (1 : ℝ) else 2) = A
      have hA_bound : |(B.mul wB (erfRatioB k)).mid| + (B.mul wB (erfRatioB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul wB (erfRatioB k)).mid (w * rat)
        rw [abs_of_nonneg (mul_nonneg hw0 hrat_nn)] at htri
        have heps_small : eps ≤ 1 / 100 := by rw [heps_val]; norm_num
        rw [← hA_def]; split_ifs with hk2
        · have hrat2 : rat ≤ 5 / 21 := by
            rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
            exact_mod_cast erf_rat_bound_ge3 (k + 1) (by omega)
          have hwr : w * rat ≤ 20 / 21 := by
            have := mul_le_mul hw4 hrat2 hrat_nn (by norm_num); linarith
          linarith
        · have hwr : w * rat ≤ 4 / 3 := by
            have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
          linarith
      have hacc_val := abs_erfTail_le hw0 hw4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 42 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (erfTail w (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by rw [← hA_def]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul wB (erfRatioB k)) accB)
          (w * rat * erfTail w (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul wB (erfRatioB k)) accB).rad ≤ A * accB.rad + 60 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 18 * eps := by rw [heps_val]; norm_num
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 42)]
      have hp2_mid_le : |(B.mul (B.mul wB (erfRatioB k)) accB).mid| ≤ 100 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul wB (erfRatioB k)) accB).mid
          (w * rat * erfTail w (k + 1) m)
        have hwr : w * rat ≤ 4 / 3 := by
          have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
        have hval : |w * rat * erfTail w (k + 1) m| ≤ 80 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
          have := mul_le_mul hwr hacc_val (abs_nonneg _) (by norm_num)
          linarith
        have hA2 : A ≤ 2 := by rw [← hA_def]; split_ifs <;> norm_num
        have he60 : 60 * eps ≤ 1 := by rw [heps_val]; norm_num
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul wB (erfRatioB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)) (erfTail w k (m + 1)) := by
        rw [← erfTail_step, hrat_def]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)).rad ≤
          (2 : ℝ) ^ (2 - min k 2) * ((m + 1 : ℕ) : ℝ) * (60 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk2 : 2 ≤ k
        · have hm1' : 2 - min (k + 1) 2 = 0 := by omega
          have hm2' : 2 - min k 2 = 0 := by omega
          have hA1 : A = 1 := by rw [← hA_def]; exact if_pos hk2
          rw [hm1', pow_zero, one_mul] at ha_rad
          rw [hm2', pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA2 : A = 2 := by rw [← hA_def]; exact if_neg hk2
          rw [hA2] at hp2_rad_le
          interval_cases k
          · have c1 : (2 : ℝ) ^ (2 - min (0 + 1) 2) = 2 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (2 : ℝ) ^ (2 - min (1 + 1) 2) = 1 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 1 2) = 2 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (erfTail w 31 0) := by rw [erfTail_zero_right]; exact Bmem_one
  obtain ⟨hq_ok, hq_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hq_mem : Bmem (erfIntHorner wB 31 B.one) (erfTail w 0 31) :=
    Bmem_erfIntHorner hw_mem 31 0 h1_mem
  have hq_abs : |(erfIntHorner wB 31 B.one).mid| + (erfIntHorner wB 31 B.one).rad ≤ 42 := by
    have hin := hq_mem hq_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (erfIntHorner wB 31 B.one).mid (erfTail w 0 31)
    have hv := abs_erfTail_le hw0 hw4 0 31
    have hq1 : (erfIntHorner wB 31 B.one).rad ≤ 1 := by
      refine hq_rad.trans ?_; rw [heps_val]; norm_num
    linarith
  obtain ⟨hpoly_ok, hpoly_rad⟩ := B_mul_ok_rad (a := eB) (A := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith) hq_abs (by norm_num) (by norm_num)
  rw [hok, hq_ok] at hpoly_ok; simp only [band] at hpoly_ok
  rw [he_rad] at hpoly_rad
  unfold erfInt32; dsimp only []
  rw [hneq0, bsel_false, hwB_def]
  clear hwB_def
  refine ⟨by rw [hnn_ok, hle2_ok, hpoly_ok]; rfl, ?_⟩
  unfold B.rad at hpoly_rad hq_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  rw [heps_val] at hq_rad
  have hnum : (2 : ℝ) ^ 46 / 2 ^ 96 + (2 * (4 * 31 * (60 * (20 / 2 ^ 96))) + 4 / 2 ^ 96) ≤
      3 / 2 ^ 51 := by norm_num
  linarith

end
end YuHalf.Profile.NewtonOk

theorem solution :
    (∀ (m1 : ℕ) (hm : 3 ≤ m1), (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1)) ∧
    (∀ {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30), (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96) ∧
    (∀ {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100), (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51) := ⟨@YuHalf.Profile.NewtonOk.erf_rat_bound_ge3, @YuHalf.Profile.NewtonOk.expNeg32_ok_rad, @YuHalf.Profile.NewtonOk.erfInt32_ok_rad⟩
