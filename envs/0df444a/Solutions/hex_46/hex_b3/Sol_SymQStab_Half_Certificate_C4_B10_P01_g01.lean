-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:16.320959+00:00
-- url     : https://prove2.me/submissions/88478488-01d5-4946-bc0d-b37fbaf70e45

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B10_sub_40_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 55382996 104091317) (.lf 55382996 104091317)) (.spC (.lf 55816523 103115883) (.lf 55816523 103115883))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_40_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 56366998 102509717) (.lf 56366998 102509717)) (.spC (.lf 56947247 102122885) (.spC (.lf 57114084 102067272) (.lf 57114084 102067272)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_40_p2 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 57415174 101942932) (.lf 57415174 101942932)) (.spC (.lf 57752579 101830463) (.lf 57752579 101830463))) (.spC (.spC (.lf 58063525 101802014) (.lf 58063525 101802014)) (.spC (.lf 58433356 101773566) (.lf 58433356 101773566)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_40_p3 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 58748015 101772224) (.lf 58748015 101772224)) (.spC (.spT (.lf 50272504 86580808) (.lf 59035601 101800924)) (.spT (.lf 50395420 86543595) (.lf 59179942 101800924)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_40_p4 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50567940 86520232) (.lf 59382535 101829792)) (.spT (.lf 50716306 86504352) (.lf 59556763 101858830))) (.spC (.spT (.lf 50865107 86488511) (.lf 59731502 101888039)) (.spT (.lf 51014345 86940559) (.lf 59906753 101917247)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_40 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 55382996 104091317) (.lf 55382996 104091317)) (.spC (.lf 55816523 103115883) (.lf 55816523 103115883))) (.spC (.spC (.lf 56366998 102509717) (.lf 56366998 102509717)) (.spC (.lf 56947247 102122885) (.spC (.lf 57114084 102067272) (.lf 57114084 102067272))))) (.spC (.spC (.spC (.spC (.lf 57415174 101942932) (.lf 57415174 101942932)) (.spC (.lf 57752579 101830463) (.lf 57752579 101830463))) (.spC (.spC (.lf 58063525 101802014) (.lf 58063525 101802014)) (.spC (.lf 58433356 101773566) (.lf 58433356 101773566)))) (.spC (.spC (.spC (.lf 58748015 101772224) (.lf 58748015 101772224)) (.spC (.spT (.lf 50272504 86580808) (.lf 59035601 101800924)) (.spT (.lf 50395420 86543595) (.lf 59179942 101800924)))) (.spC (.spC (.spT (.lf 50567940 86520232) (.lf 59382535 101829792)) (.spT (.lf 50716306 86504352) (.lf 59556763 101858830))) (.spC (.spT (.lf 50865107 86488511) (.lf 59731502 101888039)) (.spT (.lf 51014345 86940559) (.lf 59906753 101917247))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B10_sub_40_p0 c4_B10_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B10_sub_40_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B10_sub_40_p3 c4_B10_sub_40_p4)))

private theorem c4_B10_sub_41_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 100251088 189615009) (.lf 100251088 189615009)) (.spC (.lf 101930170 189516240) (.lf 101930170 189516240))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_41_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 87416122 160606690) (.lf 103126853 189611117)) (.spT (.lf 88231891 160538627) (.lf 104089236 189813724))) (.spC (.spT (.lf 88967199 160549507) (.lf 104956696 190068578)) (.spT (.lf 89708592 160922716) (.lf 105831335 190274375)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_41_p2 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 90460094 160976848) (.lf 106717898 190574391)) (.spT (.lf 91080290 161035234) (.lf 107449559 190835698))) (.spC (.spT (.lf 91463157 161194974) (.lf 108400779 191259253)) (.spT (.lf 92225350 161690234) (.lf 109304119 191578079)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_41_p3 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92949101 161830695) (.lf 110161898 191953089)) (.spT (.lf 93678114 161972447) (.lf 111025912 192331095))) (.spC (.spT (.lf 94412866 162169317) (.lf 111896731 192766079)) (.spT (.lf 95153360 162368153) (.lf 112774352 193204890)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_41 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 100251088 189615009) (.lf 100251088 189615009)) (.spC (.lf 101930170 189516240) (.lf 101930170 189516240))) (.spC (.spC (.spT (.lf 87416122 160606690) (.lf 103126853 189611117)) (.spT (.lf 88231891 160538627) (.lf 104089236 189813724))) (.spC (.spT (.lf 88967199 160549507) (.lf 104956696 190068578)) (.spT (.lf 89708592 160922716) (.lf 105831335 190274375))))) (.spC (.spC (.spC (.spT (.lf 90460094 160976848) (.lf 106717898 190574391)) (.spT (.lf 91080290 161035234) (.lf 107449559 190835698))) (.spC (.spT (.lf 91463157 161194974) (.lf 108400779 191259253)) (.spT (.lf 92225350 161690234) (.lf 109304119 191578079)))) (.spC (.spC (.spT (.lf 92949101 161830695) (.lf 110161898 191953089)) (.spT (.lf 93678114 161972447) (.lf 111025912 192331095))) (.spC (.spT (.lf 94412866 162169317) (.lf 111896731 192766079)) (.spT (.lf 95153360 162368153) (.lf 112774352 193204890)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B10_sub_41_p0 c4_B10_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B10_sub_41_p2 c4_B10_sub_41_p3))

private theorem c4_B10_sub_42_p0 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 159639938 304239321) (.lf 189202890 361887077)) (.spT (.lf 163110372 304855703) (.lf 193315996 363756671))) (.spC (.spT (.lf 166328159 306751821) (.lf 197129670 365274691)) (.spT (.lf 169936857 307814989) (.lf 201406645 367607587)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_42_p1 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 172959939 310338960) (.lf 204989557 369593754)) (.spT (.lf 175554844 311191820) (.lf 209032744 371615347))) (.spC (.spT (.lf 178683978 313213954) (.lf 212758597 373883398)) (.spT (.lf 181849639 315288403) (.lf 216527942 376186886)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_42 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 159639938 304239321) (.lf 189202890 361887077)) (.spT (.lf 163110372 304855703) (.lf 193315996 363756671))) (.spC (.spT (.lf 166328159 306751821) (.lf 197129670 365274691)) (.spT (.lf 169936857 307814989) (.lf 201406645 367607587)))) (.spC (.spC (.spT (.lf 172959939 310338960) (.lf 204989557 369593754)) (.spT (.lf 175554844 311191820) (.lf 209032744 371615347))) (.spC (.spT (.lf 178683978 313213954) (.lf 212758597 373883398)) (.spT (.lf 181849639 315288403) (.lf 216527942 376186886))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B10_sub_42_p0 c4_B10_sub_42_p1)

theorem c4_B10_sub_43 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 310281799 595584037) (.lf 367741391 713376202)) (.spT (.lf 323023836 604225914) (.lf 384623730 722918393))) (.spC (.spT (.lf 337549791 611046962) (.lf 400059012 732939942)) (.spT (.lf 350997990 619800743) (.lf 415997618 743300036)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_44 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 607158762 1194466568) (.lf 607158762 1194466568)) (.lf 719595569 1433394785)) (.spT (.lf 660726869 1228954838) (.lf 781275189 1471577407))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_45 :
    evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1185589769 2403034641) (.lf 1185589769 2403034641)) (.lf 1392252206 2870744366)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_47_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15701059 26554798) (.lf 20198347 34129178)) (.spT (.lf 15639846 26426835) (.lf 20119601 33971686))) (.spT (.spC (.lf 15548384 26196382) (.spT (.lf 13348844 22373699) (.lf 15533200 26135646))) (.lf 20001942 33697110))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 15442684 25936048) (.spT (.lf 13245137 22112843) (.lf 15412522 25845563))) (.lf 19865965 33385785)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13180601 21995872) (.lf 15337427 25710405)) (.spT (.lf 13129115 21868091) (.lf 15277515 25568115))) (.lf 19730560 33056942)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12957055 21757878) (.lf 15215625 25442912)) (.spT (.lf 12906639 21631605) (.lf 15156420 25302300))) (.lf 19596179 32749617)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p4 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12856222 21513725) (.lf 15097215 25170082)) (.spT (.lf 12871181 21401234) (.lf 15045764 25045130))) (.lf 19462612 32453862)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p5 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12762297 21235059) (.lf 14986917 24923245)) (.spT (.lf 12693850 21123311) (.lf 14906539 24791717))) (.lf 19348682 32179001)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p6 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12619712 21013945) (.lf 14819478 24660926)) (.spT (.lf 12558152 20944987) (.lf 14747188 24574178))) (.lf 19141844 31896950)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p7 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12480313 20823365) (.lf 14655780 24430061)) (.spT (.lf 12394998 20676272) (.lf 14555594 24258313))) (.lf 18948888 31607455)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p8 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12334628 20618100) (.lf 14484701 24182695)) (.spT (.lf 12262355 20511680) (.lf 14399830 24055388))) (.lf 18727694 31248016)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p9 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12227428 20480860) (.lf 14358814 24070563)) (.spT (.lf 12143760 20315937) (.lf 14260562 23881077))) (.lf 18583079 31114218)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p10 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12102461 20304125) (.lf 14212064 23857141)) (.spT (.lf 12007911 20123699) (.lf 14101033 23648957))) (.lf 18375194 30761718)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p11 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11951808 20040139) (.lf 14035150 23548926)) (.spT (.lf 11905303 19999180) (.lf 13980539 23494315))) (.lf 18260296 30709160)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p12 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11824167 19879710) (.lf 13885260 23351026)) (.spT (.lf 11766657 19694094) (.lf 13817725 23256476))) (.lf 18065283 30407777)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p13 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11720937 19608480) (.lf 13764036 23157020)) (.spT (.lf 11579448 19511534) (.lf 13723790 23049698))) (.lf 17942472 30179214)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_47_p14 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11539969 19424637) (.lf 13677000 22950738)) (.spT (.lf 11511809 19326442) (.lf 13643625 22843939))) (.lf 17855118 29952094)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_47 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15701059 26554798) (.lf 20198347 34129178)) (.spT (.lf 15639846 26426835) (.lf 20119601 33971686))) (.spT (.spC (.lf 15548384 26196382) (.spT (.lf 13348844 22373699) (.lf 15533200 26135646))) (.lf 20001942 33697110))) (.spC (.spT (.spC (.lf 15442684 25936048) (.spT (.lf 13245137 22112843) (.lf 15412522 25845563))) (.lf 19865965 33385785)) (.spT (.spC (.spT (.lf 13180601 21995872) (.lf 15337427 25710405)) (.spT (.lf 13129115 21868091) (.lf 15277515 25568115))) (.lf 19730560 33056942)))) (.spC (.spC (.spT (.spC (.spT (.lf 12957055 21757878) (.lf 15215625 25442912)) (.spT (.lf 12906639 21631605) (.lf 15156420 25302300))) (.lf 19596179 32749617)) (.spT (.spC (.spT (.lf 12856222 21513725) (.lf 15097215 25170082)) (.spT (.lf 12871181 21401234) (.lf 15045764 25045130))) (.lf 19462612 32453862))) (.spC (.spT (.spC (.spT (.lf 12762297 21235059) (.lf 14986917 24923245)) (.spT (.lf 12693850 21123311) (.lf 14906539 24791717))) (.lf 19348682 32179001)) (.spT (.spC (.spT (.lf 12619712 21013945) (.lf 14819478 24660926)) (.spT (.lf 12558152 20944987) (.lf 14747188 24574178))) (.lf 19141844 31896950))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12480313 20823365) (.lf 14655780 24430061)) (.spT (.lf 12394998 20676272) (.lf 14555594 24258313))) (.lf 18948888 31607455)) (.spT (.spC (.spT (.lf 12334628 20618100) (.lf 14484701 24182695)) (.spT (.lf 12262355 20511680) (.lf 14399830 24055388))) (.lf 18727694 31248016))) (.spC (.spT (.spC (.spT (.lf 12227428 20480860) (.lf 14358814 24070563)) (.spT (.lf 12143760 20315937) (.lf 14260562 23881077))) (.lf 18583079 31114218)) (.spT (.spC (.spT (.lf 12102461 20304125) (.lf 14212064 23857141)) (.spT (.lf 12007911 20123699) (.lf 14101033 23648957))) (.lf 18375194 30761718)))) (.spC (.spC (.spT (.spC (.spT (.lf 11951808 20040139) (.lf 14035150 23548926)) (.spT (.lf 11905303 19999180) (.lf 13980539 23494315))) (.lf 18260296 30709160)) (.spT (.spC (.spT (.lf 11824167 19879710) (.lf 13885260 23351026)) (.spT (.lf 11766657 19694094) (.lf 13817725 23256476))) (.lf 18065283 30407777))) (.spC (.spT (.spC (.spT (.lf 11720937 19608480) (.lf 13764036 23157020)) (.spT (.lf 11579448 19511534) (.lf 13723790 23049698))) (.lf 17942472 30179214)) (.spT (.spC (.spT (.lf 11539969 19424637) (.lf 13677000 22950738)) (.spT (.lf 11511809 19326442) (.lf 13643625 22843939))) (.lf 17855118 29952094)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p1 c4_B10_sub_47_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p3 c4_B10_sub_47_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p5 c4_B10_sub_47_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p7 c4_B10_sub_47_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p9 c4_B10_sub_47_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p11 c4_B10_sub_47_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B10_sub_47_p13 c4_B10_sub_47_p14))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 55382996 104091317) (.lf 55382996 104091317)) (.spC (.lf 55816523 103115883) (.lf 55816523 103115883))) (.spC (.spC (.lf 56366998 102509717) (.lf 56366998 102509717)) (.spC (.lf 56947247 102122885) (.spC (.lf 57114084 102067272) (.lf 57114084 102067272))))) (.spC (.spC (.spC (.spC (.lf 57415174 101942932) (.lf 57415174 101942932)) (.spC (.lf 57752579 101830463) (.lf 57752579 101830463))) (.spC (.spC (.lf 58063525 101802014) (.lf 58063525 101802014)) (.spC (.lf 58433356 101773566) (.lf 58433356 101773566)))) (.spC (.spC (.spC (.lf 58748015 101772224) (.lf 58748015 101772224)) (.spC (.spT (.lf 50272504 86580808) (.lf 59035601 101800924)) (.spT (.lf 50395420 86543595) (.lf 59179942 101800924)))) (.spC (.spC (.spT (.lf 50567940 86520232) (.lf 59382535 101829792)) (.spT (.lf 50716306 86504352) (.lf 59556763 101858830))) (.spC (.spT (.lf 50865107 86488511) (.lf 59731502 101888039)) (.spT (.lf 51014345 86940559) (.lf 59906753 101917247))))))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 100251088 189615009) (.lf 100251088 189615009)) (.spC (.lf 101930170 189516240) (.lf 101930170 189516240))) (.spC (.spC (.spT (.lf 87416122 160606690) (.lf 103126853 189611117)) (.spT (.lf 88231891 160538627) (.lf 104089236 189813724))) (.spC (.spT (.lf 88967199 160549507) (.lf 104956696 190068578)) (.spT (.lf 89708592 160922716) (.lf 105831335 190274375))))) (.spC (.spC (.spC (.spT (.lf 90460094 160976848) (.lf 106717898 190574391)) (.spT (.lf 91080290 161035234) (.lf 107449559 190835698))) (.spC (.spT (.lf 91463157 161194974) (.lf 108400779 191259253)) (.spT (.lf 92225350 161690234) (.lf 109304119 191578079)))) (.spC (.spC (.spT (.lf 92949101 161830695) (.lf 110161898 191953089)) (.spT (.lf 93678114 161972447) (.lf 111025912 192331095))) (.spC (.spT (.lf 94412866 162169317) (.lf 111896731 192766079)) (.spT (.lf 95153360 162368153) (.lf 112774352 193204890)))))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 159639938 304239321) (.lf 189202890 361887077)) (.spT (.lf 163110372 304855703) (.lf 193315996 363756671))) (.spC (.spT (.lf 166328159 306751821) (.lf 197129670 365274691)) (.spT (.lf 169936857 307814989) (.lf 201406645 367607587)))) (.spC (.spC (.spT (.lf 172959939 310338960) (.lf 204989557 369593754)) (.spT (.lf 175554844 311191820) (.lf 209032744 371615347))) (.spC (.spT (.lf 178683978 313213954) (.lf 212758597 373883398)) (.spT (.lf 181849639 315288403) (.lf 216527942 376186886))))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 310281799 595584037) (.lf 367741391 713376202)) (.spT (.lf 323023836 604225914) (.lf 384623730 722918393))) (.spC (.spT (.lf 337549791 611046962) (.lf 400059012 732939942)) (.spT (.lf 350997990 619800743) (.lf 415997618 743300036)))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 607158762 1194466568) (.lf 607158762 1194466568)) (.lf 719595569 1433394785)) (.spT (.lf 660726869 1228954838) (.lf 781275189 1471577407))) = true) ∧
    (evalC4Tree fn4_B10_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1185589769 2403034641) (.lf 1185589769 2403034641)) (.lf 1392252206 2870744366)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15701059 26554798) (.lf 20198347 34129178)) (.spT (.lf 15639846 26426835) (.lf 20119601 33971686))) (.spT (.spC (.lf 15548384 26196382) (.spT (.lf 13348844 22373699) (.lf 15533200 26135646))) (.lf 20001942 33697110))) (.spC (.spT (.spC (.lf 15442684 25936048) (.spT (.lf 13245137 22112843) (.lf 15412522 25845563))) (.lf 19865965 33385785)) (.spT (.spC (.spT (.lf 13180601 21995872) (.lf 15337427 25710405)) (.spT (.lf 13129115 21868091) (.lf 15277515 25568115))) (.lf 19730560 33056942)))) (.spC (.spC (.spT (.spC (.spT (.lf 12957055 21757878) (.lf 15215625 25442912)) (.spT (.lf 12906639 21631605) (.lf 15156420 25302300))) (.lf 19596179 32749617)) (.spT (.spC (.spT (.lf 12856222 21513725) (.lf 15097215 25170082)) (.spT (.lf 12871181 21401234) (.lf 15045764 25045130))) (.lf 19462612 32453862))) (.spC (.spT (.spC (.spT (.lf 12762297 21235059) (.lf 14986917 24923245)) (.spT (.lf 12693850 21123311) (.lf 14906539 24791717))) (.lf 19348682 32179001)) (.spT (.spC (.spT (.lf 12619712 21013945) (.lf 14819478 24660926)) (.spT (.lf 12558152 20944987) (.lf 14747188 24574178))) (.lf 19141844 31896950))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12480313 20823365) (.lf 14655780 24430061)) (.spT (.lf 12394998 20676272) (.lf 14555594 24258313))) (.lf 18948888 31607455)) (.spT (.spC (.spT (.lf 12334628 20618100) (.lf 14484701 24182695)) (.spT (.lf 12262355 20511680) (.lf 14399830 24055388))) (.lf 18727694 31248016))) (.spC (.spT (.spC (.spT (.lf 12227428 20480860) (.lf 14358814 24070563)) (.spT (.lf 12143760 20315937) (.lf 14260562 23881077))) (.lf 18583079 31114218)) (.spT (.spC (.spT (.lf 12102461 20304125) (.lf 14212064 23857141)) (.spT (.lf 12007911 20123699) (.lf 14101033 23648957))) (.lf 18375194 30761718)))) (.spC (.spC (.spT (.spC (.spT (.lf 11951808 20040139) (.lf 14035150 23548926)) (.spT (.lf 11905303 19999180) (.lf 13980539 23494315))) (.lf 18260296 30709160)) (.spT (.spC (.spT (.lf 11824167 19879710) (.lf 13885260 23351026)) (.spT (.lf 11766657 19694094) (.lf 13817725 23256476))) (.lf 18065283 30407777))) (.spC (.spT (.spC (.spT (.lf 11720937 19608480) (.lf 13764036 23157020)) (.spT (.lf 11579448 19511534) (.lf 13723790 23049698))) (.lf 17942472 30179214)) (.spT (.spC (.spT (.lf 11539969 19424637) (.lf 13677000 22950738)) (.spT (.lf 11511809 19326442) (.lf 13643625 22843939))) (.lf 17855118 29952094)))))) = true) :=
  ⟨c4_B10_sub_40, c4_B10_sub_41, c4_B10_sub_42, c4_B10_sub_43, c4_B10_sub_44, c4_B10_sub_45, c4_B10_bot_s1_0, c4_B10_sub_47⟩
