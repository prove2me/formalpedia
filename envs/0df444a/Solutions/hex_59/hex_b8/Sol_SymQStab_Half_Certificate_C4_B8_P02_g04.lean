-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:14:42.67994+00:00
-- url     : https://prove2.me/submissions/1326239e-e9a9-4c3a-b45c-8dcba260eb43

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_72_p0 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14449245 18540230) (.lf 16890442 21641210)) (.spT (.lf 14442214 18500643) (.lf 16882223 21600114))) (.lf 26694611 34165849)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p1 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14414068 18460680) (.lf 16849322 21554110)) (.spT (.lf 14407044 18412920) (.lf 16841111 21504843))) (.lf 26668555 34074735)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p2 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14399999 18319142) (.lf 16832875 21475306)) (.spT (.lf 14378946 18274538) (.lf 16808266 21426087))) (.lf 26642524 33983710)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p3 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14299321 18231068) (.lf 16791864 21379543)) (.spT (.lf 14285357 18193147) (.lf 16775465 21338547))) (.lf 26629521 33906439)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p4 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14271437 18158673) (.lf 16759119 21301007)) (.spT (.lf 14264462 18119253) (.lf 16750928 21260052))) (.lf 26603573 33815698)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p5 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14244613 18085176) (.lf 16727619 21221605)) (.spT (.lf 14230810 18039589) (.lf 16711410 21172978))) (.lf 26590589 33738540)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p6 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14223851 18002531) (.lf 16703238 21134388)) (.spT (.lf 14210055 17973167) (.lf 16687037 21101986))) (.lf 26577587 33661403)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p7 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14201817 17931328) (.lf 16677363 21058334)) (.spT (.lf 14155353 17860977) (.lf 16661013 21017458))) (.lf 26551657 33581303)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p8 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14167056 17821612) (.lf 16636543 20973457)) (.spT (.lf 14134563 17788927) (.lf 16636543 20940772))) (.lf 26538705 33514830)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p9 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14089873 17721354) (.lf 16622154 20902938)) (.spT (.lf 14076167 17692110) (.lf 16605985 20870599))) (.lf 26694707 33437861)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p10 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14069294 17649534) (.lf 16597876 20826471)) (.spT (.lf 14055594 17604143) (.lf 16581715 20777987))) (.lf 26681672 33371435)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p11 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14048731 17583370) (.lf 16573618 20755665)) (.spT (.lf 14048731 17551063) (.lf 16573618 20723357))) (.lf 26668644 33294503)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p12 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14028182 17511664) (.lf 16549376 20679318)) (.spT (.lf 14014496 17482463) (.lf 16533230 20647027))) (.lf 26655616 33228177)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p13 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14007653 17451856) (.lf 16525157 20614874)) (.spT (.lf 14000810 17429182) (.lf 16517084 20590656))) (.lf 26655616 33175430)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p14 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13990633 17387507) (.lf 16505079 20546683)) (.spT (.lf 13977024 17358469) (.lf 16489024 20514572))) (.lf 26642620 33109184)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_72_p15 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13912614 17327346) (.lf 16489024 20483449)) (.spT (.lf 13899067 17298309) (.lf 16472968 20451338))) (.lf 26726932 33130262)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_72 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14449245 18540230) (.lf 16890442 21641210)) (.spT (.lf 14442214 18500643) (.lf 16882223 21600114))) (.lf 26694611 34165849)) (.spT (.spC (.spT (.lf 14414068 18460680) (.lf 16849322 21554110)) (.spT (.lf 14407044 18412920) (.lf 16841111 21504843))) (.lf 26668555 34074735))) (.spC (.spT (.spC (.spT (.lf 14399999 18319142) (.lf 16832875 21475306)) (.spT (.lf 14378946 18274538) (.lf 16808266 21426087))) (.lf 26642524 33983710)) (.spT (.spC (.spT (.lf 14299321 18231068) (.lf 16791864 21379543)) (.spT (.lf 14285357 18193147) (.lf 16775465 21338547))) (.lf 26629521 33906439)))) (.spC (.spC (.spT (.spC (.spT (.lf 14271437 18158673) (.lf 16759119 21301007)) (.spT (.lf 14264462 18119253) (.lf 16750928 21260052))) (.lf 26603573 33815698)) (.spT (.spC (.spT (.lf 14244613 18085176) (.lf 16727619 21221605)) (.spT (.lf 14230810 18039589) (.lf 16711410 21172978))) (.lf 26590589 33738540))) (.spC (.spT (.spC (.spT (.lf 14223851 18002531) (.lf 16703238 21134388)) (.spT (.lf 14210055 17973167) (.lf 16687037 21101986))) (.lf 26577587 33661403)) (.spT (.spC (.spT (.lf 14201817 17931328) (.lf 16677363 21058334)) (.spT (.lf 14155353 17860977) (.lf 16661013 21017458))) (.lf 26551657 33581303))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14167056 17821612) (.lf 16636543 20973457)) (.spT (.lf 14134563 17788927) (.lf 16636543 20940772))) (.lf 26538705 33514830)) (.spT (.spC (.spT (.lf 14089873 17721354) (.lf 16622154 20902938)) (.spT (.lf 14076167 17692110) (.lf 16605985 20870599))) (.lf 26694707 33437861))) (.spC (.spT (.spC (.spT (.lf 14069294 17649534) (.lf 16597876 20826471)) (.spT (.lf 14055594 17604143) (.lf 16581715 20777987))) (.lf 26681672 33371435)) (.spT (.spC (.spT (.lf 14048731 17583370) (.lf 16573618 20755665)) (.spT (.lf 14048731 17551063) (.lf 16573618 20723357))) (.lf 26668644 33294503)))) (.spC (.spC (.spT (.spC (.spT (.lf 14028182 17511664) (.lf 16549376 20679318)) (.spT (.lf 14014496 17482463) (.lf 16533230 20647027))) (.lf 26655616 33228177)) (.spT (.spC (.spT (.lf 14007653 17451856) (.lf 16525157 20614874)) (.spT (.lf 14000810 17429182) (.lf 16517084 20590656))) (.lf 26655616 33175430))) (.spC (.spT (.spC (.spT (.lf 13990633 17387507) (.lf 16505079 20546683)) (.spT (.lf 13977024 17358469) (.lf 16489024 20514572))) (.lf 26642620 33109184)) (.spT (.spC (.spT (.lf 13912614 17327346) (.lf 16489024 20483449)) (.spT (.lf 13899067 17298309) (.lf 16472968 20451338))) (.lf 26726932 33130262)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p0 c4_B8_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p2 c4_B8_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p4 c4_B8_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p6 c4_B8_sub_72_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p8 c4_B8_sub_72_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p10 c4_B8_sub_72_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p12 c4_B8_sub_72_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B8_sub_72_p14 c4_B8_sub_72_p15))))

private theorem c4_B8_sub_73_p0 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 40897650 54280541) (.spT (.lf 36264713 48149888) (.lf 40897650 54220633))) (.spC (.spT (.lf 36264713 48029836) (.lf 40897650 54100581)) (.spT (.lf 36140216 47764148) (.lf 40937589 54000733)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p1 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36300163 47644168) (.lf 40937628 53880760)) (.spT (.lf 36317887 47541178) (.lf 40957617 53780815))) (.spC (.spT (.lf 36317870 47441274) (.lf 40957598 53680908)) (.spT (.lf 36335612 47338183) (.lf 40977606 53580865)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p2 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36353302 47255402) (.lf 40997557 53501124)) (.spT (.lf 36210836 47152210) (.lf 41017585 53400983))) (.spC (.spT (.lf 36246233 47065872) (.lf 41057680 53320753)) (.spT (.lf 36281630 46979573) (.lf 41097775 53240562)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p3 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36299294 46896550) (.lf 41117784 53160587)) (.spT (.lf 36317018 46813183) (.lf 41137861 53080279))) (.spC (.spT (.lf 36352492 46746820) (.lf 41178045 53020038)) (.spT (.lf 36387993 46740772) (.lf 41218257 52939612)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p4 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36405091 46596417) (.lf 41237625 52878711)) (.spT (.lf 36360039 46529842) (.lf 41277916 52818275))) (.spC (.spT (.lf 36395564 46463223) (.lf 41318246 52757799)) (.spT (.lf 36431124 46396518) (.lf 41358615 52697245)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p5 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36385861 46329709) (.lf 41399024 52636592)) (.spT (.lf 36439187 46259793) (.lf 41459697 52575919))) (.spC (.spT (.lf 36456997 46216218) (.lf 41479961 52535431)) (.spT (.lf 36510427 46146166) (.lf 41540752 52474640)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p6 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36545666 46099567) (.lf 41580847 52434149)) (.spT (.lf 36599252 46049633) (.lf 41641816 52393503))) (.spC (.spT (.lf 36635011 46002749) (.lf 41682501 52352818)) (.spT (.lf 36670805 45955819) (.lf 41723227 52312092)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_73_p7 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36724636 45905643) (.lf 41784475 52271247)) (.spT (.lf 36778484 45937194) (.lf 41845742 52230402))) (.spC (.spT (.lf 36832377 45907540) (.lf 41907060 52209969)) (.spT (.lf 36886357 45775389) (.lf 41968477 52169024)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_73 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40897650 54280541) (.spT (.lf 36264713 48149888) (.lf 40897650 54220633))) (.spC (.spT (.lf 36264713 48029836) (.lf 40897650 54100581)) (.spT (.lf 36140216 47764148) (.lf 40937589 54000733)))) (.spC (.spC (.spT (.lf 36300163 47644168) (.lf 40937628 53880760)) (.spT (.lf 36317887 47541178) (.lf 40957617 53780815))) (.spC (.spT (.lf 36317870 47441274) (.lf 40957598 53680908)) (.spT (.lf 36335612 47338183) (.lf 40977606 53580865))))) (.spC (.spC (.spC (.spT (.lf 36353302 47255402) (.lf 40997557 53501124)) (.spT (.lf 36210836 47152210) (.lf 41017585 53400983))) (.spC (.spT (.lf 36246233 47065872) (.lf 41057680 53320753)) (.spT (.lf 36281630 46979573) (.lf 41097775 53240562)))) (.spC (.spC (.spT (.lf 36299294 46896550) (.lf 41117784 53160587)) (.spT (.lf 36317018 46813183) (.lf 41137861 53080279))) (.spC (.spT (.lf 36352492 46746820) (.lf 41178045 53020038)) (.spT (.lf 36387993 46740772) (.lf 41218257 52939612)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36405091 46596417) (.lf 41237625 52878711)) (.spT (.lf 36360039 46529842) (.lf 41277916 52818275))) (.spC (.spT (.lf 36395564 46463223) (.lf 41318246 52757799)) (.spT (.lf 36431124 46396518) (.lf 41358615 52697245)))) (.spC (.spC (.spT (.lf 36385861 46329709) (.lf 41399024 52636592)) (.spT (.lf 36439187 46259793) (.lf 41459697 52575919))) (.spC (.spT (.lf 36456997 46216218) (.lf 41479961 52535431)) (.spT (.lf 36510427 46146166) (.lf 41540752 52474640))))) (.spC (.spC (.spC (.spT (.lf 36545666 46099567) (.lf 41580847 52434149)) (.spT (.lf 36599252 46049633) (.lf 41641816 52393503))) (.spC (.spT (.lf 36635011 46002749) (.lf 41682501 52352818)) (.spT (.lf 36670805 45955819) (.lf 41723227 52312092)))) (.spC (.spC (.spT (.lf 36724636 45905643) (.lf 41784475 52271247)) (.spT (.lf 36778484 45937194) (.lf 41845742 52230402))) (.spC (.spT (.lf 36832377 45907540) (.lf 41907060 52209969)) (.spT (.lf 36886357 45775389) (.lf 41968477 52169024))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B8_sub_73_p0 c4_B8_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B8_sub_73_p2 c4_B8_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B8_sub_73_p4 c4_B8_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B8_sub_73_p6 c4_B8_sub_73_p7)))

private theorem c4_B8_sub_74_p0 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59425537 79130455) (.lf 68836821 91499571)) (.spT (.lf 59541829 78836829) (.lf 68971531 91230151))) (.spC (.spT (.lf 59716496 78665368) (.lf 69173859 91095045)) (.spT (.lf 59833244 78438211) (.lf 69309097 90892190)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_74_p1 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60007627 78266674) (.lf 69511097 90756949)) (.spT (.lf 60213133 78121877) (.lf 69749149 90654927))) (.spC (.spT (.lf 60419328 77942529) (.lf 69988000 90518498)) (.spT (.lf 60596511 78077220) (.lf 70193243 90415876)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_74_p2 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60802739 77963497) (.lf 70432132 90344145)) (.spT (.lf 61011070 77852127) (.lf 70673456 90275195))) (.spC (.spT (.lf 61249570 77803631) (.lf 70949728 90275263)) (.spT (.lf 61211062 77685396) (.lf 71227417 90205840)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_74_p3 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61450652 77635979) (.lf 71506213 90205431)) (.spT (.lf 61691163 77551800) (.lf 71786081 90170447))) (.spC (.spT (.lf 61932426 77502297) (.lf 72066823 90170293)) (.spT (.lf 62205256 77481766) (.lf 72384298 90205568)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_74 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 59425537 79130455) (.lf 68836821 91499571)) (.spT (.lf 59541829 78836829) (.lf 68971531 91230151))) (.spC (.spT (.lf 59716496 78665368) (.lf 69173859 91095045)) (.spT (.lf 59833244 78438211) (.lf 69309097 90892190)))) (.spC (.spC (.spT (.lf 60007627 78266674) (.lf 69511097 90756949)) (.spT (.lf 60213133 78121877) (.lf 69749149 90654927))) (.spC (.spT (.lf 60419328 77942529) (.lf 69988000 90518498)) (.spT (.lf 60596511 78077220) (.lf 70193243 90415876))))) (.spC (.spC (.spC (.spT (.lf 60802739 77963497) (.lf 70432132 90344145)) (.spT (.lf 61011070 77852127) (.lf 70673456 90275195))) (.spC (.spT (.lf 61249570 77803631) (.lf 70949728 90275263)) (.spT (.lf 61211062 77685396) (.lf 71227417 90205840)))) (.spC (.spC (.spT (.lf 61450652 77635979) (.lf 71506213 90205431)) (.spT (.lf 61691163 77551800) (.lf 71786081 90170447))) (.spC (.spT (.lf 61932426 77502297) (.lf 72066823 90170293)) (.spT (.lf 62205256 77481766) (.lf 72384298 90205568)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B8_sub_74_p0 c4_B8_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B8_sub_74_p2 c4_B8_sub_74_p3))

private theorem c4_B8_sub_75_p0 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106171816 141463223) (.lf 124678830 165814558)) (.spT (.lf 106899733 140929927) (.lf 125533631 165448214))) (.spC (.spT (.lf 107789721 140663842) (.lf 126578755 165386256)) (.spT (.lf 108741274 140383518) (.lf 127696175 165324177)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_75_p1 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109755363 140208622) (.lf 128887032 165381871)) (.spT (.lf 110215885 140176045) (.lf 130024270 165571410))) (.spC (.spT (.lf 111293630 140567697) (.lf 131295712 165698517)) (.spT (.lf 112496214 140683069) (.lf 132714427 166085440)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_75 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 106171816 141463223) (.lf 124678830 165814558)) (.spT (.lf 106899733 140929927) (.lf 125533631 165448214))) (.spC (.spT (.lf 107789721 140663842) (.lf 126578755 165386256)) (.spT (.lf 108741274 140383518) (.lf 127696175 165324177)))) (.spC (.spC (.spT (.lf 109755363 140208622) (.lf 128887032 165381871)) (.spT (.lf 110215885 140176045) (.lf 130024270 165571410))) (.spC (.spT (.lf 111293630 140567697) (.lf 131295712 165698517)) (.spT (.lf 112496214 140683069) (.lf 132714427 166085440))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B8_sub_75_p0 c4_B8_sub_75_p1)

private theorem c4_B8_sub_76_p0 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 199217828 264799841) (.lf 199217828 264799841)) (.lf 236110019 314604298)) (.spT (.lf 202947029 264807110) (.lf 240529812 314604298))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_76_p1 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 206950700 265722583) (.lf 245274904 315544048)) (.spT (.spC (.lf 211848942 266975490) (.lf 211848942 266975490)) (.lf 251080227 316995379))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_76 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 199217828 264799841) (.lf 199217828 264799841)) (.lf 236110019 314604298)) (.spT (.lf 202947029 264807110) (.lf 240529812 314604298))) (.spC (.spT (.lf 206950700 265722583) (.lf 245274904 315544048)) (.spT (.spC (.lf 211848942 266975490) (.lf 211848942 266975490)) (.lf 251080227 316995379)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B8_sub_76_p0 c4_B8_sub_76_p1)

theorem c4_B8_sub_77 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 384991660 512671657) (.lf 384991660 512671657)) (.lf 529139700 709644134)) (.spT (.spC (.lf 402962456 516848672) (.lf 402962456 516848672)) (.lf 552207810 714598766))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_78 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 738577988 1001563815) (.lf 756303860 1004518127)) (.spC (.lf 1030529509 1385290047) (.lf 1030529509 1385290047))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14449245 18540230) (.lf 16890442 21641210)) (.spT (.lf 14442214 18500643) (.lf 16882223 21600114))) (.lf 26694611 34165849)) (.spT (.spC (.spT (.lf 14414068 18460680) (.lf 16849322 21554110)) (.spT (.lf 14407044 18412920) (.lf 16841111 21504843))) (.lf 26668555 34074735))) (.spC (.spT (.spC (.spT (.lf 14399999 18319142) (.lf 16832875 21475306)) (.spT (.lf 14378946 18274538) (.lf 16808266 21426087))) (.lf 26642524 33983710)) (.spT (.spC (.spT (.lf 14299321 18231068) (.lf 16791864 21379543)) (.spT (.lf 14285357 18193147) (.lf 16775465 21338547))) (.lf 26629521 33906439)))) (.spC (.spC (.spT (.spC (.spT (.lf 14271437 18158673) (.lf 16759119 21301007)) (.spT (.lf 14264462 18119253) (.lf 16750928 21260052))) (.lf 26603573 33815698)) (.spT (.spC (.spT (.lf 14244613 18085176) (.lf 16727619 21221605)) (.spT (.lf 14230810 18039589) (.lf 16711410 21172978))) (.lf 26590589 33738540))) (.spC (.spT (.spC (.spT (.lf 14223851 18002531) (.lf 16703238 21134388)) (.spT (.lf 14210055 17973167) (.lf 16687037 21101986))) (.lf 26577587 33661403)) (.spT (.spC (.spT (.lf 14201817 17931328) (.lf 16677363 21058334)) (.spT (.lf 14155353 17860977) (.lf 16661013 21017458))) (.lf 26551657 33581303))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14167056 17821612) (.lf 16636543 20973457)) (.spT (.lf 14134563 17788927) (.lf 16636543 20940772))) (.lf 26538705 33514830)) (.spT (.spC (.spT (.lf 14089873 17721354) (.lf 16622154 20902938)) (.spT (.lf 14076167 17692110) (.lf 16605985 20870599))) (.lf 26694707 33437861))) (.spC (.spT (.spC (.spT (.lf 14069294 17649534) (.lf 16597876 20826471)) (.spT (.lf 14055594 17604143) (.lf 16581715 20777987))) (.lf 26681672 33371435)) (.spT (.spC (.spT (.lf 14048731 17583370) (.lf 16573618 20755665)) (.spT (.lf 14048731 17551063) (.lf 16573618 20723357))) (.lf 26668644 33294503)))) (.spC (.spC (.spT (.spC (.spT (.lf 14028182 17511664) (.lf 16549376 20679318)) (.spT (.lf 14014496 17482463) (.lf 16533230 20647027))) (.lf 26655616 33228177)) (.spT (.spC (.spT (.lf 14007653 17451856) (.lf 16525157 20614874)) (.spT (.lf 14000810 17429182) (.lf 16517084 20590656))) (.lf 26655616 33175430))) (.spC (.spT (.spC (.spT (.lf 13990633 17387507) (.lf 16505079 20546683)) (.spT (.lf 13977024 17358469) (.lf 16489024 20514572))) (.lf 26642620 33109184)) (.spT (.spC (.spT (.lf 13912614 17327346) (.lf 16489024 20483449)) (.spT (.lf 13899067 17298309) (.lf 16472968 20451338))) (.lf 26726932 33130262)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40897650 54280541) (.spT (.lf 36264713 48149888) (.lf 40897650 54220633))) (.spC (.spT (.lf 36264713 48029836) (.lf 40897650 54100581)) (.spT (.lf 36140216 47764148) (.lf 40937589 54000733)))) (.spC (.spC (.spT (.lf 36300163 47644168) (.lf 40937628 53880760)) (.spT (.lf 36317887 47541178) (.lf 40957617 53780815))) (.spC (.spT (.lf 36317870 47441274) (.lf 40957598 53680908)) (.spT (.lf 36335612 47338183) (.lf 40977606 53580865))))) (.spC (.spC (.spC (.spT (.lf 36353302 47255402) (.lf 40997557 53501124)) (.spT (.lf 36210836 47152210) (.lf 41017585 53400983))) (.spC (.spT (.lf 36246233 47065872) (.lf 41057680 53320753)) (.spT (.lf 36281630 46979573) (.lf 41097775 53240562)))) (.spC (.spC (.spT (.lf 36299294 46896550) (.lf 41117784 53160587)) (.spT (.lf 36317018 46813183) (.lf 41137861 53080279))) (.spC (.spT (.lf 36352492 46746820) (.lf 41178045 53020038)) (.spT (.lf 36387993 46740772) (.lf 41218257 52939612)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36405091 46596417) (.lf 41237625 52878711)) (.spT (.lf 36360039 46529842) (.lf 41277916 52818275))) (.spC (.spT (.lf 36395564 46463223) (.lf 41318246 52757799)) (.spT (.lf 36431124 46396518) (.lf 41358615 52697245)))) (.spC (.spC (.spT (.lf 36385861 46329709) (.lf 41399024 52636592)) (.spT (.lf 36439187 46259793) (.lf 41459697 52575919))) (.spC (.spT (.lf 36456997 46216218) (.lf 41479961 52535431)) (.spT (.lf 36510427 46146166) (.lf 41540752 52474640))))) (.spC (.spC (.spC (.spT (.lf 36545666 46099567) (.lf 41580847 52434149)) (.spT (.lf 36599252 46049633) (.lf 41641816 52393503))) (.spC (.spT (.lf 36635011 46002749) (.lf 41682501 52352818)) (.spT (.lf 36670805 45955819) (.lf 41723227 52312092)))) (.spC (.spC (.spT (.lf 36724636 45905643) (.lf 41784475 52271247)) (.spT (.lf 36778484 45937194) (.lf 41845742 52230402))) (.spC (.spT (.lf 36832377 45907540) (.lf 41907060 52209969)) (.spT (.lf 36886357 45775389) (.lf 41968477 52169024))))))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 59425537 79130455) (.lf 68836821 91499571)) (.spT (.lf 59541829 78836829) (.lf 68971531 91230151))) (.spC (.spT (.lf 59716496 78665368) (.lf 69173859 91095045)) (.spT (.lf 59833244 78438211) (.lf 69309097 90892190)))) (.spC (.spC (.spT (.lf 60007627 78266674) (.lf 69511097 90756949)) (.spT (.lf 60213133 78121877) (.lf 69749149 90654927))) (.spC (.spT (.lf 60419328 77942529) (.lf 69988000 90518498)) (.spT (.lf 60596511 78077220) (.lf 70193243 90415876))))) (.spC (.spC (.spC (.spT (.lf 60802739 77963497) (.lf 70432132 90344145)) (.spT (.lf 61011070 77852127) (.lf 70673456 90275195))) (.spC (.spT (.lf 61249570 77803631) (.lf 70949728 90275263)) (.spT (.lf 61211062 77685396) (.lf 71227417 90205840)))) (.spC (.spC (.spT (.lf 61450652 77635979) (.lf 71506213 90205431)) (.spT (.lf 61691163 77551800) (.lf 71786081 90170447))) (.spC (.spT (.lf 61932426 77502297) (.lf 72066823 90170293)) (.spT (.lf 62205256 77481766) (.lf 72384298 90205568)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 106171816 141463223) (.lf 124678830 165814558)) (.spT (.lf 106899733 140929927) (.lf 125533631 165448214))) (.spC (.spT (.lf 107789721 140663842) (.lf 126578755 165386256)) (.spT (.lf 108741274 140383518) (.lf 127696175 165324177)))) (.spC (.spC (.spT (.lf 109755363 140208622) (.lf 128887032 165381871)) (.spT (.lf 110215885 140176045) (.lf 130024270 165571410))) (.spC (.spT (.lf 111293630 140567697) (.lf 131295712 165698517)) (.spT (.lf 112496214 140683069) (.lf 132714427 166085440))))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 199217828 264799841) (.lf 199217828 264799841)) (.lf 236110019 314604298)) (.spT (.lf 202947029 264807110) (.lf 240529812 314604298))) (.spC (.spT (.lf 206950700 265722583) (.lf 245274904 315544048)) (.spT (.spC (.lf 211848942 266975490) (.lf 211848942 266975490)) (.lf 251080227 316995379)))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 384991660 512671657) (.lf 384991660 512671657)) (.lf 529139700 709644134)) (.spT (.spC (.lf 402962456 516848672) (.lf 402962456 516848672)) (.lf 552207810 714598766))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 738577988 1001563815) (.lf 756303860 1004518127)) (.spC (.lf 1030529509 1385290047) (.lf 1030529509 1385290047))) = true) :=
  ⟨c4_B8_sub_72, c4_B8_sub_73, c4_B8_sub_74, c4_B8_sub_75, c4_B8_sub_76, c4_B8_sub_77, c4_B8_sub_78⟩
